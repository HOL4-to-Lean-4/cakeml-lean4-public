import CakeML.Misc.Misc
import CakeML.Compiler.Backend.Semantics.FlatProps
import CakeML.Compiler.Backend.Semantics.ClosProps
import CakeML.Compiler.Backend.FlatToClos
import CakeML.Compiler.Backend.Semantics.BackendProps
import CakeML.Semantics.Proofs.SemanticPrimitivesProps
import CakeML.Compiler.Backend.Semantics.FlatSem
import CakeML.Compiler.Backend.Semantics.ClosSem
import CakeML.Compiler.Backend.Proofs.ClosInterpProof
import CakeML.Prelude.BagImage
import CakeML.Aux.M9PartC.Smallnum

/-! Translation of CakeML `compiler/backend/proofs/flat_to_closProofScript.sml`: definitions and theorems. flatSem and closSem share many names: here they are written qualified or with dot notation. -/

open Classical
noncomputable section
namespace Aux.M9PartC
open HOL

theorem genlist_cons {α : Type} (f : Nat → α) (n : Nat) :
    GENLIST f (n+1) = f 0 :: GENLIST (fun i => f (i+1)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [GENLIST,ih,SNOC,GENLIST]

theorem update_len {α : Type} (xs : List α) (v : α) (n : Nat) :
    LENGTH (LUPDATE v n xs) = LENGTH xs := by
  induction xs generalizing n <;> cases n <;> simp [LUPDATE, *]

theorem update_get {α : Type} [Nonempty α] (xs : List α) (v : α) (n i : Nat)
    (hn : n < LENGTH xs) :
    EL i (LUPDATE v n xs) = if i = n then v else EL i xs := by
  induction xs generalizing n i with
  | nil => simp at hn
  | cons x xs ih =>
    cases i <;> cases n <;> simp [LUPDATE,EL,HD,TL] at hn ⊢
    exact ih _ _ hn

theorem every_iff {α : Type} {P : α → Prop} {xs : List α} :
    EVERY P xs ↔ ∀ x ∈ xs, P x := by
  induction xs <;> simp_all [EVERY]

theorem every_append {α : Type} {P : α → Prop} {xs ys : List α} :
    EVERY P (xs ++ ys) ↔ EVERY P xs ∧ EVERY P ys := by
  induction xs <;> simp_all [EVERY, and_assoc]

theorem bag_zero (b : bag Nat) : BAG_UNION EMPTY_BAG b = b := by
  funext n; simp [BAG_UNION, EMPTY_BAG]

theorem bag_zero_right (b : bag Nat) : BAG_UNION b EMPTY_BAG = b := by
  funext n; simp [BAG_UNION, EMPTY_BAG]

theorem finite_empty : FINITE_BAG (EMPTY_BAG : bag Nat) :=
  fun _ h => h.1

theorem finite_insert {b : bag Nat} {x : Nat} (h : FINITE_BAG b) :
    FINITE_BAG (BAG_INSERT x b) :=
  fun P hp => hp.2 _ (h P hp) x

theorem finite_union {b c : bag Nat} (hb : FINITE_BAG b) (hc : FINITE_BAG c) :
    FINITE_BAG (BAG_UNION b c) := by
  apply hb (fun a => FINITE_BAG (BAG_UNION a c))
  constructor
  · rw [bag_zero]; exact hc
  · intro a ha x
    have eq : BAG_UNION (BAG_INSERT x a) c = BAG_INSERT x (BAG_UNION a c) := by
      funext y
      by_cases h : y = x <;> simp [BAG_UNION,BAG_INSERT,h] <;> omega
    rw [eq]; exact finite_insert ha

theorem single_card (b : bag Nat) (x : Nat) (h : ∀ y, y ≠ x → b y = 0) :
    FINITE_BAG b ∧ BAG_CARD b = b x := by
  have rel (n : Nat) : BAG_CARD_RELn (fun y => if y = x then n else 0) n := by
    intro P hp
    induction n with
    | zero => simpa [EMPTY_BAG] using hp.1
    | succ n ih =>
      have he : (fun y => if y = x then n+1 else 0) =
          BAG_INSERT x (fun y => if y = x then n else 0) := by
        funext y; by_cases e : y = x <;> simp [BAG_INSERT,e]
      rw [he]; exact hp.2 _ _ ih x
  have he : (fun y => if y = x then b x else 0) = b := by
    funext y; by_cases e : y = x <;> simp [e, h]
  have hr := rel (b x)
  rw [he] at hr
  have hf : FINITE_BAG b := by
    intro P hp
    exact hr (fun a _ => P a) ⟨hp.1, fun a _ => hp.2 a⟩
  refine ⟨hf,?_⟩
  rw [BAG_CARD,if_pos hf]
  have card : BAG_CARD_RELn b (Classical.epsilon (BAG_CARD_RELn b)) :=
    Classical.epsilon_spec ⟨_,hr⟩
  apply card (fun a n => (∀ y, y ≠ x → a y = 0) → n = a x) _ h
  constructor
  · intro; rfl
  · intro a n ih z hz
    have e : z = x := by
      apply Classical.byContradiction
      intro ne
      have := hz z ne
      simp [BAG_INSERT] at this
    subst z
    simp [BAG_INSERT]
    rw [ih (by intro y hy; simpa [BAG_INSERT,hy] using hz y hy)]

theorem image_at (b : bag Nat) (i : Nat) :
    BAG_IMAGE Nat.succ b i = match i with
      | 0 => 0
      | n + 1 => b n := by
  cases i with
  | zero =>
    have h := single_card (BAG_FILTER (fun y => y.succ = 0) b) 0 (by simp [BAG_FILTER])
    unfold BAG_IMAGE
    dsimp only
    rw [if_pos h.1,h.2]; simp [BAG_FILTER]
  | succ n =>
    have h := single_card (BAG_FILTER (fun y => y.succ = n.succ) b) n (by
      intro y hy; simp [BAG_FILTER,hy])
    unfold BAG_IMAGE
    dsimp only
    rw [if_pos h.1,h.2]; simp [BAG_FILTER]

theorem image_union (a b : bag Nat) :
    BAG_IMAGE Nat.succ (BAG_UNION a b) =
    BAG_UNION (BAG_IMAGE Nat.succ a) (BAG_IMAGE Nat.succ b) := by
  funext n
  unfold BAG_UNION
  cases n <;> simp [image_at]

theorem image_empty : BAG_IMAGE Nat.succ EMPTY_BAG = EMPTY_BAG := by
  funext n; cases n <;> simp [image_at, EMPTY_BAG]

theorem fn_append {xs ys : List closLang.exp} :
    closProps.every_Fn_vs_NONE (xs ++ ys) ↔
      closProps.every_Fn_vs_NONE xs ∧ closProps.every_Fn_vs_NONE ys := by
  induction xs with
  | nil => simp [closProps.every_Fn_vs_NONE]
  | cons x xs ih =>
    cases xs with
    | nil => cases ys <;> simp [closProps.every_Fn_vs_NONE]
    | cons y ys => simp [closProps.every_Fn_vs_NONE] at ih ⊢; grind

theorem globals_append {xs ys : List closLang.exp} :
    closProps.elist_globals (xs ++ ys) =
      BAG_UNION (closProps.elist_globals xs) (closProps.elist_globals ys) := by
  induction xs with
  | nil => simp [closProps.elist_globals, bag_zero]
  | cons x xs ih =>
    simp only [List.cons_append,closProps.elist_globals,ih]
    funext n; simp [BAG_UNION, Nat.add_assoc]

theorem compile_decs_eq (xs : List flatLang.exp) :
    flat_to_clos.compile_decs xs = flat_to_clos.compile [] xs := by
  induction xs with
  | nil => simp [flat_to_clos.compile_decs, flat_to_clos.compile]
  | cons x xs ih =>
    rw [flat_to_clos.compile_decs,ih]
    cases xs <;> simp [flat_to_clos.compile]

theorem no_mat_every (xs : List flatLang.exp) :
    flatProps.no_Mat_decs xs ↔ EVERY flatProps.no_Mat xs := by
  induction xs <;> simp [flatProps.no_Mat_decs, EVERY, *]

end Aux.M9PartC

namespace flat_to_closProof
open HOL misc backend_common flat_to_clos
open mlstring (mlstring explode)
open flatLang (encode_ctor_tag)
open flatProps (no_Mat no_Mat_decs)
open backendProps (pure_co pure_cc)
open clos_interp (clos_interpreter)
open Aux.M9PartC

/- HOL4: evaluate ([compile_shift tra sz sh xs],env,s) =
  evaluate ([Op tra (WordOp (WordShiftVar sz sh)) xs],env,s) -/
theorem evaluate_compile_shift {κ φ : Type} {tra : backend_common.tra} {sz : ast.word_size}
    {sh : ast.shift} {xs : List closLang.exp} {env : List closSem.v} {s : closSem.state κ φ} :
    closSem.evaluate ([compile_shift tra sz sh xs], env, s) =
      closSem.evaluate ([closLang.exp.Op tra (.WordOp (.WordShiftVar sz sh)) xs], env, s) := by
  obtain ⟨en,_,_,_,_,_,_,eo,_⟩ := closSem.evaluate_def (κ := κ) (φ := φ)
  unfold compile_shift
  split
  · rename_i t i x
    split
    · rename_i h
      exact eval_shift_aux (v := .Number i) (by simp [eo,en,REVERSE]; rfl) (shift8 sh i h)
    · rfl
  · rename_i t n x
    exact eval_shift_aux (v := .Word64 n)
      (by simp [eo,en,REVERSE]; change (semanticPrimitives.Rval [closSem.make_const (.ConstWord64 n)], s) = _
          rw [closSem.make_const]) (shift64 sh n)
  · rfl

/- HOL4: closProps$set_globals (compile_shift tra sz sh xs) = elist_globals xs /\
  esgc_free (compile_shift tra sz sh xs) = EVERY esgc_free xs /\
  contains_App_SOME max_app [compile_shift tra sz sh xs] =
    contains_App_SOME max_app xs /\
  every_Fn_vs_NONE [compile_shift tra sz sh xs] = every_Fn_vs_NONE xs /\
  no_mti (compile_shift tra sz sh xs) = EVERY no_mti xs -/
theorem compile_shift_props {tra : backend_common.tra} {sz : ast.word_size} {sh : ast.shift}
    {xs : List closLang.exp} {max_app : Nat} :
    closProps.set_globals (compile_shift tra sz sh xs) = closProps.elist_globals xs ∧
    (closProps.esgc_free (compile_shift tra sz sh xs) ↔ EVERY closProps.esgc_free xs) ∧
    (closProps.contains_App_SOME max_app [compile_shift tra sz sh xs] ↔
      closProps.contains_App_SOME max_app xs) ∧
    (closProps.every_Fn_vs_NONE [compile_shift tra sz sh xs] ↔ closProps.every_Fn_vs_NONE xs) ∧
    (closProps.no_mti (compile_shift tra sz sh xs) ↔ EVERY closProps.no_mti xs) := by
  unfold compile_shift
  split
  · split <;> simp [closProps.set_globals, closProps.elist_globals, closProps.op_gbag, bag_zero,
    closProps.esgc_free, closProps.no_mti, closProps.every_Fn_vs_NONE, closProps.contains_App_SOME, every_iff]
  all_goals simp [closProps.set_globals, closProps.elist_globals, closProps.op_gbag, bag_zero,
    closProps.esgc_free, closProps.no_mti, closProps.every_Fn_vs_NONE, closProps.contains_App_SOME, every_iff]

/- HOL4: !xs ys r.
    LIST_REL r xs ys <=>
    (LENGTH xs = LENGTH ys) /\
    !n. n < LENGTH ys ==> r (EL n xs) (EL n ys) -/
theorem LIST_REL_EL {α β : Type} [Nonempty α] [Nonempty β] :
    ∀ (xs : List α) (ys : List β) (r : α → β → Prop),
      LIST_REL r xs ys ↔
        LENGTH xs = LENGTH ys ∧ ∀ n, n < LENGTH ys → r (EL n xs) (EL n ys) := by
  intro xs
  induction xs with
  | nil => intro ys r; cases ys <;> simp [LIST_REL]
  | cons x xs ih =>
    intro ys r
    cases ys with
    | nil => simp [LIST_REL]
    | cons y ys =>
      rw [LIST_REL, ih]
      simp only [LENGTH, List.length_cons, Nat.succ.injEq]
      constructor
      · rintro ⟨h,e,hr⟩
        refine ⟨e,?_⟩
        rintro (_|n) hn
        · exact h
        · exact hr n (Nat.lt_of_succ_lt_succ hn)
      · rintro ⟨e,h⟩
        exact ⟨h 0 (Nat.succ_pos _),e,fun n hn => h (n+1) (Nat.succ_lt_succ hn)⟩

/- HOL4: encode_ctor_tag tag NONE = backend_common$runtime_exn_tag tag /\
  encode_ctor_tag nil_tag (SOME ty) = nil_tag /\
  encode_ctor_tag cons_tag (SOME ty) = cons_tag /\
  encode_ctor_tag true_tag (SOME ty) = true_tag /\
  encode_ctor_tag false_tag (SOME ty) = false_tag /\
  encode_ctor_tag (if b then 1 else 0) (SOME ty) = if b then 1 else 0 -/
theorem encode_ctor_tag_simps {tag ty : Nat} {b : Prop} :
    encode_ctor_tag tag none = runtime_exn_tag tag ∧
    encode_ctor_tag nil_tag (some ty) = nil_tag ∧
    encode_ctor_tag cons_tag (some ty) = cons_tag ∧
    encode_ctor_tag true_tag (some ty) = true_tag ∧
    encode_ctor_tag false_tag (some ty) = false_tag ∧
    encode_ctor_tag (if b then 1 else 0) (some ty) = (if b then 1 else 0) := by
  by_cases h : b <;> simp [encode_ctor_tag, runtime_ctor_tag, nil_tag, cons_tag, true_tag, false_tag,h]

/- HOL4: (!n b. v_rel (Loc b n) (RefPtr b n)) /\
  (!i. v_rel (Litv (IntLit i)) (Number i)) /\
  (!c. v_rel (Litv (Char c)) (Number (& (ORD c)))) /\
  (!s. v_rel (Litv (StrLit s)) (ByteVector (MAP (n2w o ORD) (explode s)))) /\
  (!b. v_rel (Litv (Word8 b)) (Number (& (w2n b)))) /\
  (!w. v_rel (Litv (Word64 w)) (Word64 w)) /\
  (!f. v_rel (Litv (Float64 f)) (Word64 f)) /\
  (!vs ws. LIST_REL v_rel vs ws ==> v_rel (Conv NONE vs) (Block 0 ws)) /\
  (!vs ws t r. LIST_REL v_rel vs ws ==> v_rel (Conv (SOME (t,r)) vs) (Block (encode_ctor_tag t r) ws)) /\
  (!vs ws. LIST_REL v_rel vs ws ==> v_rel (Vectorv vs) (Block 0 ws)) /\
  (!env m db n e.
     env_rel env m db /\ no_Mat e ==>
     v_rel (Closure env n e)
           (Closure NONE [] db 1 (HD (compile (SOME n::m) [e])))) /\
  (!funs n env m db.
    n < LENGTH funs /\ env_rel env m db /\ ALL_DISTINCT (MAP FST funs) /\
    EVERY no_Mat (MAP (SND o SND) funs) ==>
     v_rel (Recclosure env funs (FST (EL n funs)))
      (Recclosure NONE [] db (MAP
            (λ(f,v,x). (1, HD (compile
                       (SOME v::(MAP (λn. SOME (FST n)) funs ++ m))
                       [x]))) funs) n)) -/
mutual
inductive v_rel : flatSem.v → closSem.v → Prop where
  | loc {n b} : v_rel (.Loc b n) (.RefPtr b n)
  | lit_int {i} : v_rel (.Litv (.IntLit i)) (.Number i)
  | lit_char {c} : v_rel (.Litv (.Char c)) (.Number (Int.ofNat (ORD c)))
  | lit_str {s} : v_rel (.Litv (.StrLit s)) (.ByteVector (MAP (n2w ∘ ORD) (explode s)))
  | lit_word8 {b : word8} : v_rel (.Litv (.Word8 b)) (.Number (Int.ofNat (w2n b)))
  | lit_word64 {w} : v_rel (.Litv (.Word64 w)) (.Word64 w)
  | lit_float64 {f} : v_rel (.Litv (.Float64 f)) (.Word64 f)
  | conv_none {vs ws} : LENGTH vs = LENGTH ws →
      (∀ i, i < LENGTH vs → v_rel (EL i vs) (EL i ws)) → v_rel (.Conv none vs) (.Block 0 ws)
  | conv_some {vs ws t r} : LENGTH vs = LENGTH ws →
      (∀ i, i < LENGTH vs → v_rel (EL i vs) (EL i ws)) →
      v_rel (.Conv (some (t, r)) vs) (.Block (encode_ctor_tag t r) ws)
  | vectorv {vs ws} : LENGTH vs = LENGTH ws →
      (∀ i, i < LENGTH vs → v_rel (EL i vs) (EL i ws)) → v_rel (.Vectorv vs) (.Block 0 ws)
  | closure {env m db n e} : env_rel env m db → no_Mat e →
      v_rel (.Closure env n e) (.Closure none [] db 1 (HD (compile (some n :: m) [e])))
  | recclosure {funs : List (ast.varN × ast.varN × flatLang.exp)} {n env m db} : n < LENGTH funs →
      env_rel env m db → ALL_DISTINCT (MAP Prod.fst funs) →
      EVERY no_Mat (MAP (Prod.snd ∘ Prod.snd) funs) →
      v_rel (.Recclosure env funs (EL n funs).1)
        (.Recclosure none [] db
          (MAP (fun q => (1, HD (compile (some q.2.1 :: (MAP (fun n => some n.1) funs ++ m)) [q.2.2])))
            funs) n)

/- HOL4: (!env m db.
    (!n x. ALOOKUP env.v n = SOME x ==>
           findi (SOME n) m < LENGTH db /\
           v_rel x (EL (findi (SOME n) m) db)) ==>
     env_rel env (m:mlstring option list) (db:closSem$v list)) -/
inductive env_rel : flatSem.environment flatSem.v → List (Option mlstring) → List closSem.v → Prop where
  | intro {env : flatSem.environment flatSem.v} {m : List (Option mlstring)} {db : List closSem.v} :
      (∀ n x, ALOOKUP env.v n = some x → findi (some n) m < LENGTH db) →
      (∀ n x, ALOOKUP env.v n = some x → v_rel x (EL (findi (some n) m) db)) → env_rel env m db
end

/- HOL4: (v_rel (Loc b n) x1 ⇔ x1 = RefPtr b n) ∧ (v_rel (Litv (IntLit l1)) x1 ⇔ x1 = Number l1) ∧
  (v_rel (Litv (StrLit s)) x1 ⇔ x1 = ByteVector (MAP (n2w ∘ ORD) (explode s))) ∧
  (v_rel (Litv (Char c)) x1 ⇔ x1 = Number (&ORD c)) ∧ (v_rel (Litv (Word8 b)) x1 ⇔ x1 = Number (&w2n b)) ∧
  (v_rel (Litv (Word64 w)) x1 ⇔ x1 = Word64 w) ∧ (v_rel (Litv (Float64 w)) x1 ⇔ x1 = Word64 w) ∧
  (v_rel (Vectorv y) x1 ⇔ ∃ws. x1 = Block 0 ws ∧ LIST_REL v_rel y ws) ∧
  (v_rel (Conv x y) x1 ⇔
   (∃ws. x = NONE ∧ x1 = Block 0 ws ∧ LIST_REL v_rel y ws) ∨
   ∃ws t r. x = SOME (t,r) ∧ x1 = Block (encode_ctor_tag t r) ws ∧ LIST_REL v_rel y ws) ∧
  (v_rel (Closure x y z) x1 ⇔
   ∃m db. x1 = Closure NONE [] db 1 (HD (compile (SOME y::m) [z])) ∧ env_rel x m db ∧ no_Mat z) ∧
  (v_rel (Recclosure x y t) x1 ⇔
   ∃n m db.
     t = FST (EL n y) ∧
     x1 = Recclosure NONE [] db (MAP (λ(f,v,x). (1,HD (compile (SOME v::(MAP (λn. SOME (FST n)) y ++ m)) [x]))) y) n ∧
     n < LENGTH y ∧ env_rel x m db ∧ ALL_DISTINCT (MAP FST y) ∧ EVERY no_Mat (MAP (SND ∘ SND) y))

The source computes this theorem; the statement is the saved one. HOL4 uses the names `b`, `x`, `y` at several
types; these are different variables, here `b'`, `cx`, `cy`, `vy`, `rx`, `ry`. -/
theorem v_rel_def {b : Prop} {n : Nat} {x1 : closSem.v} {l1 : Int} {s : mlstring} {c : char}
    {b' : word8} {w : word64} {vy cy : List flatSem.v}
    {cx : Option (flatLang.ctor_id × flatLang.type_id)} {x rx : flatSem.environment flatSem.v}
    {y t : ast.varN} {z : flatLang.exp} {ry : List (ast.varN × ast.varN × flatLang.exp)} :
    (v_rel (.Loc b n) x1 ↔ x1 = .RefPtr b n) ∧
    (v_rel (.Litv (.IntLit l1)) x1 ↔ x1 = .Number l1) ∧
    (v_rel (.Litv (.StrLit s)) x1 ↔ x1 = .ByteVector (MAP (n2w ∘ ORD) (explode s))) ∧
    (v_rel (.Litv (.Char c)) x1 ↔ x1 = .Number (Int.ofNat (ORD c))) ∧
    (v_rel (.Litv (.Word8 b')) x1 ↔ x1 = .Number (Int.ofNat (w2n b'))) ∧
    (v_rel (.Litv (.Word64 w)) x1 ↔ x1 = .Word64 w) ∧
    (v_rel (.Litv (.Float64 w)) x1 ↔ x1 = .Word64 w) ∧
    (v_rel (.Vectorv vy) x1 ↔ ∃ ws, x1 = .Block 0 ws ∧ LIST_REL v_rel vy ws) ∧
    (v_rel (.Conv cx cy) x1 ↔
      (∃ ws, cx = none ∧ x1 = .Block 0 ws ∧ LIST_REL v_rel cy ws) ∨
      ∃ ws t r, cx = some (t, r) ∧ x1 = .Block (encode_ctor_tag t r) ws ∧ LIST_REL v_rel cy ws) ∧
    (v_rel (.Closure x y z) x1 ↔
      ∃ m db, x1 = .Closure none [] db 1 (HD (compile (some y :: m) [z])) ∧ env_rel x m db ∧
        no_Mat z) ∧
    (v_rel (.Recclosure rx ry t) x1 ↔
      ∃ n m db, t = (EL n ry).1 ∧
        x1 = .Recclosure none [] db
          (MAP (fun q => (1, HD (compile (some q.2.1 :: (MAP (fun n => some n.1) ry ++ m)) [q.2.2])))
            ry) n ∧
        n < LENGTH ry ∧ env_rel rx m db ∧ ALL_DISTINCT (MAP Prod.fst ry) ∧
        EVERY no_Mat (MAP (Prod.snd ∘ Prod.snd) ry)) := by
  have pack {vs ws} (hl : LENGTH vs = LENGTH ws)
      (hr : ∀ i, i < LENGTH vs → v_rel (EL i vs) (EL i ws)) :
      LIST_REL v_rel vs ws :=
    (LIST_REL_EL ..).mpr ⟨hl, by rwa [← hl]⟩
  have unpack {vs ws} (hr : LIST_REL v_rel vs ws) :
      LENGTH vs = LENGTH ws ∧ ∀ i, i < LENGTH vs → v_rel (EL i vs) (EL i ws) := by
    obtain ⟨e,h⟩ := (LIST_REL_EL ..).mp hr
    exact ⟨e, by rwa [e]⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try exact ⟨fun h => by cases h; rfl, by rintro rfl; constructor⟩
  · constructor
    · intro h; cases h with
      | vectorv hl hr => exact ⟨_, rfl,pack hl hr⟩
    · rintro ⟨ws,rfl,h⟩
      exact .vectorv (unpack h).1 (unpack h).2
  · constructor
    · intro h; cases h with
      | conv_none hl hr => exact .inl ⟨_,rfl,rfl,pack hl hr⟩
      | conv_some hl hr => exact .inr ⟨_,_,_,rfl,rfl,pack hl hr⟩
    · rintro (⟨ws,rfl,rfl,h⟩ | ⟨ws,t,r,rfl,rfl,h⟩)
      · exact .conv_none (unpack h).1 (unpack h).2
      · exact .conv_some (unpack h).1 (unpack h).2
  · constructor
    · intro h; cases h with
      | closure he hn => exact ⟨_,_,rfl,he,hn⟩
    · rintro ⟨m,db,rfl,he,hn⟩; exact .closure he hn
  · constructor
    · intro h; cases h with
      | recclosure a b c d => exact ⟨_,_,_,rfl,rfl,a,b,c,d⟩
    · rintro ⟨i,m,db,rfl,rfl,a,b,c,d⟩; exact .recclosure a b c d

/- HOL4: env_rel env m db ⇔
  ∀n x. ALOOKUP env.v n = SOME x ⇒
        findi (SOME n) m < LENGTH db ∧ v_rel x (EL (findi (SOME n) m) db)

The source computes this theorem; the statement is the saved one. -/
theorem env_rel_def {env : flatSem.environment flatSem.v} {m : List (Option mlstring)}
    {db : List closSem.v} :
    env_rel env m db ↔
      ∀ n x, ALOOKUP env.v n = some x →
        findi (some n) m < LENGTH db ∧ v_rel x (EL (findi (some n) m) db) := by
  constructor
  · rintro ⟨a,b⟩ n x h
    exact ⟨a n x h,b n x h⟩
  · intro h
    exact ⟨fun n x e => (h n x e).1, fun n x e => (h n x e).2⟩

/- HOL4: store_rel refs t_refs =
    !i. if LENGTH refs <= i then FLOOKUP t_refs i = NONE else
          case EL i refs of
          | Refv v => (?x. FLOOKUP t_refs i = SOME (ValueArray [x]) /\ v_rel v x)
          | Thunk m v => (?x. FLOOKUP t_refs i = SOME (Thunk m x) /\ v_rel v x)
          | Varray vs => (?xs. FLOOKUP t_refs i = SOME (ValueArray xs) /\
                               LIST_REL v_rel vs xs)
          | W8array bs => FLOOKUP t_refs i = SOME (ByteArray bs) -/
def store_rel (refs : List (semanticPrimitives.store_v flatSem.v))
    (t_refs : fmap Nat (closSem.ref closSem.v)) : Prop :=
  ∀ i, if LENGTH refs ≤ i then FLOOKUP t_refs i = none
    else
      match EL i refs with
      | .Refv v => ∃ x, FLOOKUP t_refs i = some (.ValueArray [x]) ∧ v_rel v x
      | .Thunk m v => ∃ x, FLOOKUP t_refs i = some (.Thunk m x) ∧ v_rel v x
      | .Varray vs => ∃ xs, FLOOKUP t_refs i = some (.ValueArray xs) ∧ LIST_REL v_rel vs xs
      | .W8array bs => FLOOKUP t_refs i = some (.ByteArray bs)

/- HOL4: inc_compile_decs' decs = (compile_decs decs ++
    compile_decs [Con None NONE []], []) -/
def inc_compile_decs' {α : Type} (decs : List flatLang.exp) : List closLang.exp × List α :=
  (compile_decs decs ++ compile_decs [.Con .None none []], [])

/- HOL4: install_config_rel' ic co cc = (
    (!i. no_Mat_decs (SND (ic.compile_oracle i))) /\
    co = pure_co inc_compile_decs' o ic.compile_oracle /\
    ic.compile = pure_cc inc_compile_decs' cc
  )

HOL4 types the second lists of the programs of `co` and `cc` generally and independently; `state_rel`
instantiates both as in `clos_prog`. -/
def install_config_rel' {κ α β : Type} (ic : flatSem.install_config κ)
    (co : Nat → κ × (List closLang.exp × List α))
    (cc : κ → List closLang.exp × List β →Option (mlstring × List word64 × κ)) : Prop :=
  (∀ i, no_Mat_decs (ic.compile_oracle i).2) ∧
  co = pure_co inc_compile_decs' ∘ ic.compile_oracle ∧
  ic.compile = pure_cc inc_compile_decs' cc

/- HOL4: state_rel (s:('c, 'ffi) flatSem$state) (t:('c,'ffi) closSem$state) <=>
    1 <= t.max_app ∧
    s.ffi = t.ffi ∧
    s.clock = t.clock ∧
    store_rel s.refs t.refs ∧
    LENGTH t.globals ≠ 0 ∧
    LIST_REL (OPTREL v_rel) s.globals (TL t.globals) ∧
    install_config_rel' s.eval_config t.compile_oracle t.compile ∧
    s.ptr_eq_oracle = t.ptr_eq_oracle -/
def state_rel {κ φ : Type} (s : flatSem.state κ φ) (t : closSem.state κ φ) : Prop :=
  1 ≤ t.max_app ∧ s.ffi = t.ffi ∧ s.clock = t.clock ∧ store_rel s.refs t.refs ∧
  LENGTH t.globals ≠ 0 ∧ LIST_REL (OPTREL v_rel) s.globals (TL t.globals) ∧
  install_config_rel' s.eval_config t.compile_oracle t.compile ∧
  s.ptr_eq_oracle = t.ptr_eq_oracle

/- HOL4: !x y xs. v_rel x y /\ flatSem$v_to_list x = SOME xs ==>
           ?ys. closSem$v_to_list y = SOME ys /\ LIST_REL v_rel xs ys -/
theorem v_rel_to_list :
    ∀ (x : flatSem.v) (y : closSem.v) (xs : List flatSem.v),
      v_rel x y ∧ flatSem.v_to_list x = some xs →
      ∃ ys, closSem.v_to_list y = some ys ∧ LIST_REL v_rel xs ys := by
  intro x
  induction x using flatSem.v_to_list.induct
  all_goals simp_all [flatSem.v_to_list,OPTION_MAP]
  · intro y hv
    cases hv with
    | conv_some hl hr =>
      have := List.length_eq_zero_iff.mp hl.symm
      subst_vars
      exact ⟨[],by simp [closSem.v_to_list,encode_ctor_tag,runtime_ctor_tag,nil_tag],trivial⟩
  · rename_i c t a b he ih
    intro y xs hv h
    cases hb : flatSem.v_to_list b <;> simp [hb] at h
    subst xs
    cases hv with
    | @conv_some _ ws _ _ hl hr =>
      rcases ws with _|⟨u,_|⟨v,_|ws⟩⟩ <;> simp at hl
      all_goals try omega
      obtain ⟨ys,hy,hr'⟩ := ih v _ (hr 1 (by simp)) hb
      exact ⟨u :: ys,by simp [closSem.v_to_list,encode_ctor_tag,runtime_ctor_tag,cons_tag,hy],
        by rw [LIST_REL]; exact ⟨hr 0 (by simp),hr'⟩⟩

/- HOL4: !xs ys.
    LIST_REL v_rel xs ys ==>
    v_rel (list_to_v xs) (list_to_v ys) -/
theorem IMP_v_rel_to_list :
    ∀ (xs : List flatSem.v) (ys : List closSem.v),
      LIST_REL v_rel xs ys → v_rel (flatSem.list_to_v xs) (closSem.list_to_v ys) := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil => exact .conv_some rfl (by simp)
    | cons => simp [LIST_REL] at h
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil => simp [LIST_REL] at h
    | cons y ys =>
      rw [LIST_REL] at h
      simp only [flatSem.list_to_v, closSem.list_to_v]
      apply v_rel.conv_some
      · rfl
      · rintro (_|_|i) hi
        · exact h.1
        · exact ih ys h.2
        · simp at hi; omega

/- HOL4: state_rel s1 t1 /\ store_lookup i s1.refs = SOME (Refv v) ==>
  ?w. FLOOKUP t1.refs i = SOME (ValueArray [w]) /\ v_rel v w -/
theorem lookup_refv {κ φ : Type} {s1 : flatSem.state κ φ} {t1 : closSem.state κ φ} {i : Nat}
    {v : flatSem.v} :
    state_rel s1 t1 ∧ semanticPrimitives.store_lookup i s1.refs = some (.Refv v) →
    ∃ w, FLOOKUP t1.refs i = some (.ValueArray [w]) ∧ v_rel v w := by
  rintro ⟨hs,hl⟩
  have hr := hs.2.2.2.1 i
  unfold semanticPrimitives.store_lookup at hl
  split at hl
  · rename_i hi
    rw [if_neg (Nat.not_le.mpr hi),Option.some.inj hl] at hr
    exact hr
  · contradiction

/- HOL4: state_rel s1 t1 /\ store_lookup i s1.refs = SOME (W8array bytes) ==>
  FLOOKUP t1.refs i = SOME (ByteArray bytes) -/
theorem lookup_byte_array {κ φ : Type} {s1 : flatSem.state κ φ} {t1 : closSem.state κ φ} {i : Nat}
    {bytes : List word8} :
    state_rel s1 t1 ∧ semanticPrimitives.store_lookup i s1.refs = some (.W8array bytes) →
    FLOOKUP t1.refs i = some (.ByteArray bytes) := by
  rintro ⟨hs,hl⟩
  have hr := hs.2.2.2.1 i
  unfold semanticPrimitives.store_lookup at hl
  split at hl
  · rename_i hi
    rw [if_neg (Nat.not_le.mpr hi),Option.some.inj hl] at hr
    exact hr
  · contradiction

/- HOL4: state_rel s1 t1 /\ store_lookup i s1.refs = SOME (Varray vs) ==>
  ?ws. FLOOKUP t1.refs i = SOME (ValueArray ws) /\ LIST_REL v_rel vs ws -/
theorem lookup_array {κ φ : Type} {s1 : flatSem.state κ φ} {t1 : closSem.state κ φ} {i : Nat}
    {vs : List flatSem.v} :
    state_rel s1 t1 ∧ semanticPrimitives.store_lookup i s1.refs = some (.Varray vs) →
    ∃ ws, FLOOKUP t1.refs i = some (.ValueArray ws) ∧ LIST_REL v_rel vs ws := by
  rintro ⟨hs,hl⟩
  have hr := hs.2.2.2.1 i
  unfold semanticPrimitives.store_lookup at hl
  split at hl
  · rename_i hi
    rw [if_neg (Nat.not_le.mpr hi),Option.some.inj hl] at hr
    exact hr
  · contradiction

/- HOL4: state_rel s t /\ v_rel v w /\
  flatSem$index_witness_length s.refs v = SOME len ==>
  ?limit. closSem$smallnum_witness_length t.refs w = SOME limit /\ len <= limit -/
theorem smallnum_witness_bound {κ φ : Type} {s : flatSem.state κ φ} {t : closSem.state κ φ}
    {v : flatSem.v} {w : closSem.v} {len : Nat} :
    state_rel s t ∧ v_rel v w ∧ flatSem.index_witness_length s.refs v = some len →
    ∃ limit, closSem.smallnum_witness_length t.refs w = some limit ∧ len ≤ limit := by
  rintro ⟨hs,hv,h⟩
  cases hv <;> simp [flatSem.index_witness_length] at h
  · split at h
    · rename_i vs he
      obtain ⟨ws,hw,hr⟩ := lookup_array ⟨hs,he⟩
      have hl := ((LIST_REL_EL ..).mp hr).1
      simp [closSem.smallnum_witness_length,hw,← Option.some.inj h,hl]
    · rename_i bs he
      have hw := lookup_byte_array ⟨hs,he⟩
      simp [closSem.smallnum_witness_length,hw,← Option.some.inj h]
    · contradiction
  · simp [closSem.smallnum_witness_length,MAP,mlstring.LENGTH_explode,← h]
  · rename_i vs ws hl hr
    simp [closSem.smallnum_witness_length,← h,hl]

/- HOL4: state_rel s t /\ LIST_REL v_rel (REVERSE witnesses) ws /\
  backendProps$unsafe_index_bound (flatSem$index_witness_length s.refs)
    witnesses = SOME bound ==>
  ?target_bound.
    backendProps$unsafe_index_bound (closSem$smallnum_witness_length t.refs)
      ws = SOME target_bound /\ LENGTH witnesses < 2 /\
    !i. index_in_bounds bound i ==> index_in_bounds target_bound i -/
theorem smallnum_args_bound {κ φ : Type} {s : flatSem.state κ φ} {t : closSem.state κ φ}
    {witnesses : List flatSem.v} {ws : List closSem.v} {bound : Option Nat} :
    state_rel s t ∧ LIST_REL v_rel (REVERSE witnesses) ws ∧
      backendProps.unsafe_index_bound (flatSem.index_witness_length s.refs) witnesses = some bound →
    ∃ target_bound,
      backendProps.unsafe_index_bound (closSem.smallnum_witness_length t.refs) ws =
        some target_bound ∧
      LENGTH witnesses < 2 ∧
      ∀ i, semanticPrimitives.index_in_bounds bound i →
        semanticPrimitives.index_in_bounds target_bound i := by
  rintro ⟨hs,hr,hb⟩
  rcases witnesses with _ | ⟨v,_ | ⟨v',vs⟩⟩
  · cases ws <;> simp [REVERSE,LIST_REL,backendProps.unsafe_index_bound] at hr hb ⊢
    subst bound; simp
  · rcases ws with _ | ⟨w,_ | ⟨w',ws⟩⟩ <;> simp [REVERSE,LIST_REL] at hr
    cases h : flatSem.index_witness_length s.refs v <;>
      simp [backendProps.unsafe_index_bound, h, OPTION_MAP] at hb
    obtain ⟨limit,hw,hle⟩ := smallnum_witness_bound ⟨hs,hr,h⟩
    subst bound
    refine ⟨some limit, by simp [backendProps.unsafe_index_bound,hw,OPTION_MAP], by simp, ?_⟩
    simp only [semanticPrimitives.index_in_bounds]
    intro i hi; omega
  · simp [backendProps.unsafe_index_bound] at hb

/- HOL4: 2 <= LENGTH xs /\ LENGTH xs <= 3 ==>
  compile_unsafe_index tt f xs = f xs -/
theorem compile_unsafe_index_arity {α : Type} {tt : α} {f : List closLang.exp → closLang.exp}
    {xs : List closLang.exp} :
    2 ≤ LENGTH xs ∧ LENGTH xs ≤ 3 → compile_unsafe_index tt f xs = f xs := by
  intro h
  exact if_pos (by omega)

/- HOL4: state_rel s1 t1 /\ store_lookup i s1.refs = SOME (Thunk m v) ==>
  ?w. FLOOKUP t1.refs i = SOME (Thunk m w) /\ v_rel v w -/
theorem lookup_thunk {κ φ : Type} {s1 : flatSem.state κ φ} {t1 : closSem.state κ φ} {i : Nat}
    {m : ast.thunk_mode} {v : flatSem.v} :
    state_rel s1 t1 ∧ semanticPrimitives.store_lookup i s1.refs = some (.Thunk m v) →
    ∃ w, FLOOKUP t1.refs i = some (.Thunk m w) ∧ v_rel v w := by
  rintro ⟨hs,hl⟩
  have hr := hs.2.2.2.1 i
  unfold semanticPrimitives.store_lookup at hl
  split at hl
  · rename_i hi
    rw [if_neg (Nat.not_le.mpr hi),Option.some.inj hl] at hr
    exact hr
  · contradiction

/- HOL4: env_rel (env with v updated_by f) m db /\ v_rel v1 v2 ==>
  env_rel (env with v updated_by (\xs. (n,v1) :: f xs)) (SOME n :: m) (v2 :: db)

The field update of HOL4 may change the type of the values, so the type of the values of `env` is general. -/
theorem env_rel_CONS_upd {α : Type} {env : flatSem.environment α}
    {f : List (ast.varN × α) → List (ast.varN × flatSem.v)} {m : List (Option mlstring)}
    {db : List closSem.v} {n : ast.varN} {v1 : flatSem.v} {v2 : closSem.v} :
    env_rel { env with v := f env.v } m db ∧ v_rel v1 v2 →
    env_rel { env with v := (fun xs => (n, v1) :: f xs) env.v } (some n :: m) (v2 :: db) := by
  rw [env_rel_def,env_rel_def]
  rintro ⟨he,hv⟩ k x h
  by_cases e : k = n
  · subst k
    simp [ALOOKUP] at h
    subst x
    simp [findi,EL,HD,hv]
  · simp [ALOOKUP, Ne.symm e] at h
    have hr := he k x h
    simpa [findi,e,Nat.add_comm 1,EL,TL] using hr

/- HOL4: env_rel (env with <| v := xs |>) m db /\ v_rel v1 v2 ==>
  env_rel (env with <| v := (n,v1) :: xs |>) (SOME n :: m) (v2 :: db)

The field update of HOL4 may change the type of the values, so the type of the values of `env` is general. -/
theorem env_rel_CONS {α : Type} {env : flatSem.environment α} {xs : List (ast.varN × flatSem.v)}
    {m : List (Option mlstring)} {db : List closSem.v} {n : ast.varN} {v1 : flatSem.v}
    {v2 : closSem.v} :
    env_rel { env with v := xs } m db ∧ v_rel v1 v2 →
    env_rel { env with v := (n, v1) :: xs } (some n :: m) (v2 :: db) := by exact env_rel_CONS_upd (env := env) (f := fun _ => xs)

/- HOL4: !name_prefix prefix db_prefix env m db.
    env_rel env m db /\
    LIST_REL v_rel (MAP SND prefix) db_prefix /\
    name_prefix = MAP (SOME o FST) prefix ==>
    env_rel (env1 with <| v := prefix ++ env.v |>) (name_prefix ++ m)
      (db_prefix ++ db)

`prefix` is a Lean keyword, here `pre`. The type of the values of the free variable `env1` is general. -/
theorem env_rel_APPEND {α : Type} {env1 : flatSem.environment α} :
    ∀ (name_prefix : List (Option mlstring)) (pre : List (ast.varN × flatSem.v))
      (db_prefix : List closSem.v) (env : flatSem.environment flatSem.v)
      (m : List (Option mlstring)) (db : List closSem.v),
      env_rel env m db ∧ LIST_REL v_rel (MAP Prod.snd pre) db_prefix ∧
        name_prefix = MAP (some ∘ Prod.fst) pre →
      env_rel { env1 with v := pre ++ env.v } (name_prefix ++ m) (db_prefix ++ db) := by
  intro names pre
  induction pre generalizing names with
  | nil =>
    rintro ds env m db ⟨he,hr,rfl⟩
    cases ds <;> simp [LIST_REL,MAP] at hr ⊢
    exact he
  | cons a pre ih =>
    obtain ⟨n,v⟩ := a
    rintro ds env m db ⟨he,hr,rfl⟩
    cases ds with
    | nil => simp [LIST_REL,MAP] at hr
    | cons w ds =>
      simp only [MAP,List.map_cons,LIST_REL] at hr
      exact env_rel_CONS (env := env1) ⟨ih _ ds env m db ⟨he,hr.2,rfl⟩,hr.1⟩

/- HOL4: initial_state' b ffi ma code co cc pe k =
    <| max_app := ma; clock := k; ffi := ffi; code := code; compile := cc;
       compile_oracle := co;
       globals := [SOME (if b then
                           Closure NONE [] [] 1 clos_interpreter
                         else Unit)];
       refs := FEMPTY; ptr_eq_oracle := pe|> -/
def initial_state' {κ φ : Type} (b : Prop) (ffi : ffi.ffi_state φ) (ma : Nat)
    (code : fmap Nat (Nat × closLang.exp × metadata)) (co : closSem.clos_co κ)
    (cc : closLang.clos_cc κ) (pe : Nat → Nat → Prop) (k : Nat) : closSem.state κ φ :=
  { max_app := ma, clock := k, ffi := ffi, code := code, compile := cc, compile_oracle := co,
    globals := [some (if b then .Closure none [] [] 1 clos_interpreter else closSem.Unit)],
    refs := FEMPTY, ptr_eq_oracle := pe }

/- HOL4: (initial_state' b ffi max_app FEMPTY co cc pe k' with clock := k) =
  initial_state' b ffi max_app FEMPTY co cc pe k ∧
  (initial_state' b ffi max_app FEMPTY co cc pe k).clock = k -/
theorem initate_state'_clock {κ φ : Type} {b : Prop} {ffi : ffi.ffi_state φ} {max_app : Nat}
    {co : closSem.clos_co κ} {cc : closLang.clos_cc κ} {pe : Nat → Nat → Prop} {k k' : Nat} :
    { initial_state' b ffi max_app FEMPTY co cc pe k' with clock := k } =
      initial_state' b ffi max_app FEMPTY co cc pe k ∧
    (initial_state' b ffi max_app FEMPTY co cc pe k).clock = k := by exact ⟨rfl,rfl⟩

/- HOL4: 0 < max_app /\ install_config_rel' ec co cc ==>
  state_rel (initial_state ffi k ec pe)
            (initial_state' b ffi max_app FEMPTY co cc pe k) -/
theorem state_rel_initial_state {κ φ : Type} {b : Prop} {ffi : ffi.ffi_state φ} {max_app : Nat}
    {ec : flatSem.install_config κ} {co : closSem.clos_co κ} {cc : closLang.clos_cc κ}
    {pe : Nat → Nat → Prop} {k : Nat} :
    0 < max_app ∧ install_config_rel' ec co cc →
    state_rel (flatSem.initial_state ffi k ec pe)
      (initial_state' b ffi max_app FEMPTY co cc pe k) := by
  rintro ⟨h,hi⟩
  exact ⟨h,rfl,rfl,fun i => by simp [FLOOKUP,FEMPTY,flatSem.initial_state,initial_state'],
    by simp [initial_state'],trivial,hi,rfl⟩

/- HOL4: state_rel s t ==> s.clock = t.clock -/
theorem state_rel_IMP_clock {κ φ : Type} {s : flatSem.state κ φ} {t : closSem.state κ φ} :
    state_rel s t → s.clock = t.clock := by exact fun h => h.2.2.1

/- HOL4: state_rel s t ==> s.clock = t.clock /\
    state_rel (dec_clock s) (dec_clock 1 t) -/
theorem state_rel_dec_clock {κ φ : Type} {s : flatSem.state κ φ} {t : closSem.state κ φ} :
    state_rel s t →
    s.clock = t.clock ∧ state_rel (flatSem.dec_clock s) (closSem.dec_clock 1 t) := by
  rintro ⟨a,b,c,d⟩
  exact ⟨c,a,b,congrArg (· - 1) c,d⟩

/- HOL4: evaluate_decs s [d] = evaluate_dec s d -/
theorem evaluate_decs_sing {κ φ : Type} {s : flatSem.state κ φ} {d : flatLang.exp} :
    flatSem.evaluate_decs s [d] = flatSem.evaluate_dec s d := by
  have hf : flatSem.fix_clock s (flatSem.evaluate_dec s d) = flatSem.evaluate_dec s d := by
    cases h : flatSem.evaluate_dec s d with
    | mk t r =>
      have hl := flatSem.evaluate_clock.2.1 s d r t h
      simp [flatSem.fix_clock,Nat.min_eq_right hl]
  rw [flatSem.evaluate_decs]
  split <;> simp_all [flatSem.evaluate_decs]

end flat_to_closProof

namespace Aux.M9PartC
open flat_to_closProof
open HOL misc backend_common flat_to_clos
open mlstring (mlstring explode)
open flatLang (encode_ctor_tag)
open flatProps (no_Mat no_Mat_decs)
open backendProps (pure_co pure_cc)
open clos_interp (clos_interpreter)

-- The simulation uses the operation lemmas before their translated statements.
theorem early_LIST_REL_MAP_GENLIST {α β γ : Type} [Nonempty α] :
    ∀ (funs : List α) (f1 : α → β) (f2 : Nat → γ) (R : β → γ → Prop),
      (∀ n, n < LENGTH funs → R (f1 (EL n funs)) (f2 n)) →
      LIST_REL R (MAP f1 funs) (GENLIST f2 (LENGTH funs)) := by
  intro xs
  induction xs with
  | nil => simp [MAP,GENLIST,LIST_REL]
  | cons x xs ih =>
    intro f g R h
    simp only [MAP,List.map_cons,LENGTH,List.length_cons,genlist_cons,LIST_REL]
    exact ⟨h 0 (Nat.succ_pos _),ih f (fun n => g (n+1)) R
      (fun n hn => h (n+1) (Nat.succ_lt_succ hn))⟩

theorem early_dest_Constant_IMP {x : closLang.exp} {c : closLang.const} :
    dest_Constant x = some c ↔
      (∃ t, x = .Op t (.BlockOp (.Constant c)) []) ∨
      (∃ t i, x = .Op t (.IntOp (.Const i)) [] ∧ c = .ConstInt i) ∨
      (∃ t n, x = .Op t (.BlockOp (.Cons n)) [] ∧ c = .ConstCons n []) := by
  constructor
  · unfold dest_Constant
    split <;> intro h <;> cases h
    · exact .inl ⟨_,rfl⟩
    · exact .inr (.inl ⟨_,_,rfl,rfl⟩)
    · exact .inr (.inr ⟨_,_,rfl,rfl⟩)
  · rintro (⟨t,rfl⟩ | ⟨t,i,rfl,rfl⟩ | ⟨t,n,rfl,rfl⟩) <;> rfl

theorem early_dest_Constant_evaluate {κ φ : Type} {x : closLang.exp} {c : closLang.const}
    {db : List closSem.v} {s : closSem.state κ φ} :
    dest_Constant x = some c →
    closSem.evaluate ([x], db, s) = (.Rval [closSem.make_const c], s) := by
  rw [early_dest_Constant_IMP]
  rintro (⟨t,rfl⟩ | ⟨t,i,rfl,rfl⟩ | ⟨t,n,rfl,rfl⟩) <;>
    rw [closSem.evaluate] <;> split <;>
    simp_all [closSem.fix_clock,closSem.evaluate,REVERSE] <;> rename_i h <;> obtain ⟨_,rfl⟩ := h
  all_goals first | rfl | (simp [closSem.make_const]; rfl)

theorem early_dest_Constants_evaluate {κ φ : Type} {db : List closSem.v} {s : closSem.state κ φ} :
    ∀ (xs : List closLang.exp) (x : List closLang.const),
      dest_Constants xs = some x →
      closSem.evaluate (xs, db, s) = (.Rval (MAP closSem.make_const x), s) := by
  intro xs
  induction xs with
  | nil =>
    intro cs h
    simp [dest_Constants] at h
    subst cs; simp [closSem.evaluate,MAP]
  | cons x xs ih =>
    intro cs h
    rw [dest_Constants] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i hc opt cs' hcs
    cases h
    have he := early_dest_Constant_evaluate (db := db) (s := s) hc
    cases xs with
    | nil =>
      simp [dest_Constants] at hcs
      subst cs'; exact he
    | cons y ys =>
      have ht := ih cs' hcs
      rw [closSem.evaluate]
      split <;> rename_i eq <;> simp [he,closSem.fix_clock] at eq
      obtain ⟨rfl,heq⟩ := eq
      rw [← heq]
      change (match closSem.evaluate (y :: ys, db, s) with
        | (.Rval vs, s2) => (semanticPrimitives.Rval (closSem.make_const _ :: vs), s2)
        | res => res) = _
      rw [ht]; rfl

theorem early_evaluate_SmartCons {κ φ : Type} {t : backend_common.tra} {tag : Nat}
    {xs : List closLang.exp} {db : List closSem.v} {s : closSem.state κ φ} :
    closSem.evaluate ([SmartCons t tag xs], db, s) =
      closSem.evaluate ([closLang.exp.Op t (.BlockOp (.Cons tag)) xs], db, s) := by
  unfold SmartCons
  split
  · cases xs <;> simp_all [NULL]
  split
  · rfl
  rename_i cs hc
  have he := early_dest_Constants_evaluate (db := db) (s := s) _ _ hc
  rw [early_dest_Constant_evaluate (c := .ConstCons tag (REVERSE cs)) (by rfl)]
  rw [closSem.evaluate]
  have hf : closSem.fix_clock s (closSem.evaluate (xs,db,s)) =
      (.Rval (MAP closSem.make_const cs),s) := by simp [he,closSem.fix_clock]
  split <;> rename_i eq <;> rw [hf] at eq
  case h_2 => exact False.elim (eq _ _ rfl)
  cases eq
  simp [closSem.make_const,MAP,REVERSE,List.map_reverse]
  rfl

theorem early_find_recfun_EL {α β : Type} [Nonempty α] [Nonempty β] :
    ∀ (l0 : List (mlstring × α × β)) (n : Nat),
      n < LENGTH l0 ∧ ALL_DISTINCT (MAP Prod.fst l0) →
      semanticPrimitives.find_recfun (EL n l0).1 l0 = some (EL n l0).2 := by
  have mem {δ : Type} [Nonempty δ] (xs : List δ) (n : Nat) (h : n < LENGTH xs) :
      EL n xs ∈ xs := by
    induction xs generalizing n with
    | nil => simp at h
    | cons x xs ih =>
      cases n with
      | zero => exact List.mem_cons_self
      | succ n => exact List.mem_cons_of_mem _ (ih n (Nat.lt_of_succ_lt_succ h))
  intro l
  induction l with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨f,a,b⟩ := x
    rintro n ⟨hn,hd⟩
    simp only [MAP,List.map_cons,ALL_DISTINCT] at hd
    cases n with
    | zero => simp [EL,HD,semanticPrimitives.find_recfun]
    | succ n =>
      have h := Nat.lt_of_succ_lt_succ hn
      have ne : f ≠ (EL n xs).1 := fun e => hd.1 (e.symm ▸ List.mem_map_of_mem (mem xs n h))
      simp [EL,TL,semanticPrimitives.find_recfun,ne,ih n ⟨h,hd.2⟩]

theorem early_state_rel_LEAST {κ φ : Type} {s1 : flatSem.state κ φ} {t1 : closSem.state κ φ} :
    state_rel s1 t1 → LEAST (fun ptr => ¬ IN ptr (FDOM t1.refs)) = LENGTH s1.refs := by
  intro hs
  let P := fun i => ¬ IN i (FDOM t1.refs)
  have spec : ∀ i, P i ↔ LENGTH s1.refs ≤ i := by
    intro i
    have h := hs.2.2.2.1 i
    change (¬ (FLOOKUP t1.refs i).isSome = true) ↔ _
    split at h
    · simp [*]
    · rename_i hn
      cases he : EL i s1.refs <;> rw [he] at h
      all_goals first | (obtain ⟨w,hw,_⟩ := h; simp [hw,hn]) | simp [h,hn]
  have hp := (spec _).mpr (Nat.le_refl _)
  have hex : ∃ n, P n := ⟨_,hp⟩
  change LEAST P = _
  rw [LEAST,if_pos hex]
  have hmin : ∃ n, P n ∧ ∀ m, m < n → ¬P m :=
    ⟨_,hp,fun m hm h => Nat.not_le.mpr hm ((spec m).mp h)⟩
  have h := Classical.epsilon_spec hmin
  exact Nat.le_antisymm (Nat.le_of_not_lt (fun lt => h.2 _ lt hp)) ((spec _).mp h.1)

theorem early_evaluate_Let_error {κ φ : Type} {es : List closLang.exp} {env : List closSem.v}
    {s s' : closSem.state κ φ} {err : semanticPrimitives.error_result closSem.v}
    {t : backend_common.tra} {e : closLang.exp} :
    closSem.evaluate (es, env, s) = (.Rerr err, s') →
    closSem.evaluate ([closLang.exp.Let t es e], env, s) = (.Rerr err, s') := by
  intro h
  have he := closSem.fix_clock_evaluate (xs := es) (env := env) (s := s)
  rw [closSem.evaluate]
  split <;> grind

theorem early_evaluate_Op_error {κ φ : Type} {es : List closLang.exp} {env : List closSem.v}
    {s s' : closSem.state κ φ} {err : semanticPrimitives.error_result closSem.v}
    {t : backend_common.tra} {op : closLang.op} :
    closSem.evaluate (es, env, s) = (.Rerr err, s') →
    closSem.evaluate ([closLang.exp.Op t op es], env, s) = (.Rerr err, s') := by
  intro h
  have he := closSem.fix_clock_evaluate (xs := es) (env := env) (s := s)
  rw [closSem.evaluate]
  split <;> grind

theorem early_evaluate_compile_trunc_div {κ φ : Type} {xs : List closLang.exp} {db ws : List closSem.v}
    {t t1 : closSem.state κ φ} {k : Nat} {x y : Int} {tt : backend_common.tra} {is_div : Prop} :
    closSem.evaluate (xs, db, t) = (.Rval ws, t1) ∧ 2 ≤ LENGTH ws ∧ k = LENGTH ws - 2 ∧
      EL k ws = .Number y ∧ EL (k + 1) ws = .Number x →
    closSem.evaluate ([compile_trunc_div tt is_div k xs], db, t) =
      if y = 0 then (.Rerr (.Rraise (.Block (runtime_exn_tag div_tag) [])), t1)
      else (.Rval [.Number (if is_div then int_quot x y else int_rem x y)], t1) := by
  rintro ⟨he,hl,hk,hy,hx⟩
  exact eval_trunc he hl hk hy hx

theorem early_compile_op_evaluates_args {κ φ : Type} {xs : List closLang.exp} {db : List closSem.v}
    {t t1 : closSem.state κ φ} {err : semanticPrimitives.error_result closSem.v}
    {op : flatLang.op} {tra : backend_common.tra} :
    closSem.evaluate (xs, db, t) = (.Rerr err, t1) ∧ op ≠ .Src .Opapp ∧ op ≠ .Src .Eval ∧
      op ≠ .Src (.ThunkOp .ForceThunk) →
    closSem.evaluate ([compile_op tra op xs], db, t) = (.Rerr err, t1) := by
  rintro ⟨he,ha,_,_⟩
  have const (n : Int) (s : closSem.state κ φ) :
      closSem.evaluate ([closLang.exp.Op .None (.IntOp (.Const n)) []],db,s) =
        (.Rval [closSem.v.Number n],s) := by
    simpa only [closSem.make_const] using
      (early_dest_Constant_evaluate (db := db) (s := s) (c := .ConstInt n)
        (x := .Op .None (.IntOp (.Const n)) []) rfl)
  have ec := (closSem.evaluate_def (κ := κ) (φ := φ)).2.1
  have el (n : Nat) : closSem.evaluate ([arg1 xs (fun x => closLang.exp.Op tra (.MemOp .El)
      [.Op .None (.IntOp (.Const (Int.ofNat n))) [],x])],db,t) = (.Rerr err,t1) := by
    unfold arg1
    split
    · apply early_evaluate_Op_error
      simp [ec,const,he]
    · exact early_evaluate_Let_error he
  have assign : closSem.evaluate ([arg2 xs (fun x y => closLang.exp.Op tra (.MemOp .Update)
      [x,.Op .None (.IntOp (.Const 0)) [],y])],db,t) = (.Rerr err,t1) := by
    unfold arg2
    split
    · rename_i x y
      apply early_evaluate_Op_error
      rw [ec] at he ⊢
      cases hx : closSem.evaluate ([x],db,t) with
      | mk r s =>
        rw [hx] at he
        cases hy : closSem.evaluate ([y],db,s) with
        | mk ry sy =>
          cases r <;> cases ry <;> simp [ec,const,hy] at he ⊢ <;> exact he
    · exact early_evaluate_Let_error he
  have ident : closSem.evaluate ([arg1 xs (fun x => x)],db,t) = (.Rerr err,t1) := by
    unfold arg1
    split
    · exact he
    · exact early_evaluate_Let_error he
  unfold compile_op
  split
  all_goals first
    | exact early_evaluate_Op_error he
    | exact early_evaluate_Let_error he
    | exact el _
    | exact assign
    | exact ident
    | contradiction
    | skip
  all_goals try simp only [compile_arith,compile_unsafe_index,compile_smallnum_arith,
    compile_smallnum_test,compile_trunc_div,compile_smallnum_div,compile_scan] <;> skip
  all_goals repeat' first
    | exact early_evaluate_Op_error he
    | exact early_evaluate_Let_error he
    | (rw [evaluate_compile_shift]; exact early_evaluate_Op_error he)
    | split

theorem early_v_rel_Boolv {b : Prop} {v : closSem.v} :
    v_rel (flatSem.Boolv b) v ↔ v = closSem.Boolv b := by
  unfold flatSem.Boolv closSem.Boolv
  constructor
  · intro h
    cases h with
    | conv_some hl hr =>
      have hnil := List.length_eq_zero_iff.mp hl.symm
      subst_vars
      by_cases hb : b <;> simp [hb,encode_ctor_tag,runtime_ctor_tag,true_tag,false_tag]
  · rintro rfl
    by_cases hb : b <;> simp [hb,true_tag,false_tag] <;> exact .conv_some rfl (by simp)

theorem early_v_rel_Unitv {v : closSem.v} : v_rel flatSem.Unitv v ↔ v = .Block 0 [] := by
  unfold flatSem.Unitv
  constructor
  · intro h
    cases h with
    | conv_none hl hr => have hnil := List.length_eq_zero_iff.mp hl.symm; subst_vars; rfl
  · rintro rfl; exact .conv_none rfl (by simp)

theorem early_op_refs {κ φ : Type} {op : flatLang.op} {s1 s2 : flatSem.state κ φ} {vs : List flatSem.v}
    {res2 : semanticPrimitives.result flatSem.v flatSem.v} {t t1 : closSem.state κ φ}
    {xs : List closLang.exp} {db ws : List closSem.v} {tt : backend_common.tra} :
    op = .Src .Opref ∨ (∃ n, op = .El n) ∨ op = .Src .Opassign →
    flatSem.do_app s1 op vs = some (s2, res2) ∧ state_rel s1 t1 ∧
      closSem.evaluate (xs, db, t) = (.Rval ws, t1) ∧ LIST_REL v_rel vs (REVERSE ws) ∧
      LENGTH xs = LENGTH vs ∧ op ≠ .Src .Opapp ∧ op ≠ .Src (.ThunkOp .ForceThunk) →
    ∃ res2' t1, closSem.evaluate ([compile_op tt op xs], db, t) = (res2', t1) ∧ state_rel s2 t1 ∧
      semanticPrimitivesProps.result_rel (LIST_REL v_rel) v_rel (evaluate.list_result res2) res2' := by
  rintro hop ⟨h,hs,he,hr,hl,_⟩
  have num (n : Nat) : Num (Int.ofNat n) = n := by
    have h' := Classical.epsilon_spec (show ∃ k : Nat, if 0 ≤ (n : Int) then (n : Int) = k else (n : Int) = -(k : Int) from ⟨n,by simp⟩)
    change (if 0 ≤ (n : Int) then (n : Int) = Num n else (n : Int) = -(Num n : Int)) at h'
    simp at h'
    exact Int.ofNat_inj.mp h'.symm
  have nz : Num 0 = 0 := num 0
  generalize hw : REVERSE ws = zs at hr
  rcases hop with rfl|⟨n,rfl⟩|rfl
  · rcases vs with _|⟨x,_|vs⟩ <;> try contradiction
    rcases zs with _|⟨y,_|zs⟩ <;> simp [LIST_REL] at hr
    dsimp only [flatSem.do_app,semanticPrimitives.store_alloc] at h
    cases h
    simp only [compile_op]
    rw [(closSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.2.2.1]
    refine ⟨.Rval [.RefPtr True (LENGTH s1.refs)],
      { t1 with refs := FUPDATE t1.refs (LENGTH s1.refs,.ValueArray [y]) },?_,
      ⟨hs.1,hs.2.1,hs.2.2.1,?_,hs.2.2.2.2⟩,And.intro v_rel.loc trivial⟩
    · have le : LEAST (fun ptr => ¬ (ptr ∈ FDOM t1.refs)) = LENGTH s1.refs := early_state_rel_LEAST hs
      simp only [he,hw,closSem.do_app,le]
      simp
    · have last {α : Type} [Nonempty α] (as : List α) (a : α) :
          EL (LENGTH as) (as ++ [a]) = a := by
        induction as with
        | nil => rfl
        | cons x as ih => exact ih
      intro i
      have len : LENGTH (s1.refs ++ [.Refv x]) = LENGTH s1.refs + 1 := by simp
      simp only [len,FLOOKUP,FUPDATE]
      by_cases hi : i = LENGTH s1.refs
      · subst i; simp [last]; exact hr
      · simp only [if_neg hi]
        have old := hs.2.2.2.1 i
        by_cases lt : i < LENGTH s1.refs
        · rw [if_neg (by omega),el_append _ _ _ lt]
          rwa [if_neg (by omega)] at old
        · rw [if_pos (by omega)]
          rwa [if_pos (by omega)] at old
  · rcases vs with _|⟨v,_|vs⟩ <;> try contradiction
    case cons.cons => cases v <;> contradiction
    rcases zs with _|⟨z,_|zs⟩ <;> simp [LIST_REL] at hr
    obtain ⟨e,rfl⟩ := List.length_eq_one_iff.mp hl
    have hws := congrArg List.reverse hw
    simp [REVERSE] at hws
    subst ws
    have he' : closSem.evaluate ([closLang.exp.Op .None (.IntOp (.Const (Int.ofNat n))) [],e],db,t) =
        (.Rval [.Number (Int.ofNat n),z],t1) := by
      rw [(closSem.evaluate_def (κ := κ) (φ := φ)).2.1,eval_const]
      simp [he,HD]
    simp only [compile_op,arg1]
    cases v <;> try contradiction
    · dsimp only [flatSem.do_app] at h
      split at h <;> try contradiction
      rename_i hn
      cases h
      cases hr <;> rename_i len rel <;>
        refine ⟨.Rval [_],t1,?_,hs,And.intro (rel n hn) trivial⟩ <;>
        apply eval_op he' (by simp) (by simp) <;>
        simp only [REVERSE,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,
          closSem.do_app,num,← len,hn,show 0 ≤ Int.ofNat n from Int.natCast_nonneg n, true_and, if_true]
    · dsimp only [flatSem.do_app] at h
      split at h <;> try contradiction
      rename_i hn
      split at h <;> try contradiction
      rename_i x hx
      cases h
      cases hr
      obtain ⟨y,hy,hxy⟩ := lookup_refv ⟨hs,hx⟩
      refine ⟨.Rval [y],t1,?_,hs,And.intro hxy trivial⟩
      apply eval_op he' (by simp) (by simp)
      have : n = 0 := by omega
      subst n
      simp [REVERSE,closSem.do_app,hy,nz,EL,HD]
  · rcases vs with _|⟨v,vs⟩ <;> try contradiction
    cases v <;> try contradiction
    rename_i b ptr
    rcases vs with _|⟨x,_|vs⟩ <;> try contradiction
    rcases zs with _|⟨z,_|⟨y,_|zs⟩⟩ <;> simp [LIST_REL] at hr
    obtain ⟨hz,hr⟩ := hr
    cases hz
    dsimp only [flatSem.do_app] at h
    split at h <;> try contradiction
    rename_i rs ha
    cases h
    simp [semanticPrimitives.store_assign] at ha
    obtain ⟨⟨hp,ht⟩,rfl⟩ := ha
    have old : ∃ w, semanticPrimitives.store_lookup ptr s1.refs = some (.Refv w) := by
      simp [semanticPrimitives.store_lookup,hp]
      cases eq : EL ptr s1.refs <;> simp [eq,semanticPrimitives.store_v_same_type] at ht ⊢
    obtain ⟨w,hw'⟩ := old
    obtain ⟨w',hw'',_⟩ := lookup_refv ⟨hs,hw'⟩
    rcases xs with _|⟨e,_|⟨e',_|xs⟩⟩ <;> simp at hl
    have hws := congrArg List.reverse hw
    simp [REVERSE] at hws
    subst ws
    have he' : closSem.evaluate ([e,closLang.exp.Op .None (.IntOp (.Const 0)) [],e'],db,t) =
        (.Rval [y,.Number 0,.RefPtr b ptr],t1) := by
      rw [(closSem.evaluate_def (κ := κ) (φ := φ)).2.1] at he ⊢
      cases h1 : closSem.evaluate ([e],db,t) with
      | mk a u =>
        cases a <;> simp [h1] at he
        dsimp only
        rw [(closSem.evaluate_def (κ := κ) (φ := φ)).2.1,eval_const]
        cases h2 : closSem.evaluate ([e'],db,u) with
        | mk r u' =>
          cases r <;> simp [h2,HD] at he ⊢
          grind
    refine ⟨.Rval [closSem.Unit],{t1 with refs := FUPDATE t1.refs (ptr,.ValueArray [y])},?_,
      ⟨hs.1,hs.2.1,hs.2.2.1,?_,hs.2.2.2.2⟩,And.intro (early_v_rel_Unitv.mpr rfl) trivial⟩
    · simp only [compile_op,arg2]
      rw [(closSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.2.2.1]
      simp [he',REVERSE,closSem.do_app,hw'',nz,LUPDATE]
    · intro i
      simp only [update_len,update_get _ _ _ _ hp,FLOOKUP,FUPDATE]
      by_cases hi : i = ptr
      · subst i; simp [Nat.not_le.mpr hp]; exact hr
      · simp only [if_neg hi]
        exact hs.2.2.2.1 i

theorem early_op_byte_arrays {κ φ : Type} {op : flatLang.op} {s1 s2 : flatSem.state κ φ}
    {vs : List flatSem.v} {res2 : semanticPrimitives.result flatSem.v flatSem.v}
    {t t1 : closSem.state κ φ} {xs : List closLang.exp} {db ws : List closSem.v}
    {tt : backend_common.tra} :
    op = .Src .Aw8length ∨ op = .Src .Aw8alloc ∨ op = .Src .Aw8sub_unsafe ∨ op = .Src .Aw8sub ∨
      op = .Src .Aw8update_unsafe ∨ op = .Src .Aw8update →
    flatSem.do_app s1 op vs = some (s2, res2) ∧ state_rel s1 t1 ∧
      closSem.evaluate (xs, db, t) = (.Rval ws, t1) ∧ LIST_REL v_rel vs (REVERSE ws) ∧
      LENGTH xs = LENGTH vs ∧ op ≠ .Src .Opapp ∧ op ≠ .Src (.ThunkOp .ForceThunk) →
    ∃ res2' t1, closSem.evaluate ([compile_op tt op xs], db, t) = (res2', t1) ∧ state_rel s2 t1 ∧
      semanticPrimitivesProps.result_rel (LIST_REL v_rel) v_rel (evaluate.list_result res2) res2' := by
  rintro hop ⟨h,hs,he,hr,hl,_⟩
  have least : LEAST (fun ptr => ¬ (ptr ∈ FDOM t1.refs)) = LENGTH s1.refs := early_state_rel_LEAST hs
  have alloc (as : List word8) :
      state_rel {s1 with refs := s1.refs ++ [.W8array as]}
        {t1 with refs := FUPDATE t1.refs (LENGTH s1.refs,.ByteArray as)} := by
    refine ⟨hs.1,hs.2.1,hs.2.2.1,?_,hs.2.2.2.2⟩
    have last {α : Type} [Nonempty α] (as : List α) (a : α) :
        EL (LENGTH as) (as ++ [a]) = a := by
      induction as with
      | nil => rfl
      | cons x as ih => exact ih
    intro i
    have len : LENGTH (s1.refs ++ [.W8array as]) = LENGTH s1.refs + 1 := by simp
    simp only [len,FLOOKUP,FUPDATE]
    by_cases hi : i = LENGTH s1.refs
    · subst i; simp [last]
    · simp only [if_neg hi]
      have old := hs.2.2.2.1 i
      by_cases lt : i < LENGTH s1.refs
      · rw [if_neg (by omega),el_append _ _ _ lt]
        rwa [if_neg (by omega)] at old
      · rw [if_pos (by omega)]
        rwa [if_pos (by omega)] at old
  generalize hw : REVERSE ws = zs at hr
  rcases hop with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [compile_op]
  case inl =>
    rcases vs with _|⟨x,vs⟩ <;> try contradiction
    cases x <;> try contradiction
    cases vs <;> try contradiction
    rcases zs with _|⟨z,_|zs⟩ <;> simp [LIST_REL] at hr
    cases hr
    dsimp only [flatSem.do_app] at h
    split at h <;> try contradiction
    rename_i as ha
    cases h
    have hb := lookup_byte_array ⟨hs,ha⟩
    refine ⟨.Rval [.Number _],t1,?_,hs,And.intro v_rel.lit_int trivial⟩
    apply eval_op he (by simp) (by simp)
    simp only [hw,closSem.do_app,hb]
  · rcases vs with _|⟨v,vs⟩ <;> try contradiction
    cases v <;> try contradiction
    rename_i v
    cases v <;> try contradiction
    rename_i n
    rcases vs with _|⟨x,vs⟩ <;> try contradiction
    cases x <;> try contradiction
    rename_i x
    cases x <;> try contradiction
    rename_i w
    cases vs <;> try contradiction
    rcases zs with _|⟨z,_|⟨y,_|zs⟩⟩ <;> simp [LIST_REL] at hr
    obtain ⟨hz,hy⟩ := hr
    cases hz; cases hy
    have hws := congrArg List.reverse hw
    simp [REVERSE] at hws
    subst ws
    let db' : List closSem.v := [.Number ((w2n w : Int)),.Number n] ++ db
    have test : closSem.evaluate ([closLang.Op tt (.IntOp .Less)
        [.Op tt (.IntOp (.Const 0)) [],.Var tt 1]],db',t1) = (.Rval [closSem.Boolv (n < 0)],t1) := by
      have hv : closSem.evaluate ([closLang.Var tt 1],db',t1) = (.Rval [.Number n],t1) := eval_var (by simp [db'])
      exact eval_int (by simp) (eval_pair eval_const hv) rfl
    rw [eval_let he,eval_if test]
    dsimp only [flatSem.do_app,semanticPrimitives.store_alloc,I,ABS] at h
    split at h
    · rename_i hn
      cases h
      rw [if_pos hn,eval_subscript]
      exact ⟨_,_,rfl,hs,v_rel.conv_some rfl (by simp)⟩
    · rename_i hn
      cases h
      rw [if_neg hn]
      have ok : 0 ≤ n ∧ ∃ u : word8, (w2n w : Int) = (w2n u : Int) := ⟨by omega,w,rfl⟩
      refine ⟨.Rval [.RefPtr True (LENGTH s1.refs)],_,?_,alloc (REPLICATE (Num n) w),And.intro v_rel.loc trivial⟩
      have hv : closSem.evaluate ([closLang.Var tt 0,.Var tt 1],db',t1) =
          (.Rval [.Number ((w2n w : Int)),.Number n],t1) :=
        eval_pair (eval_var (by simp [db'])) (eval_var (by simp [db']))
      rw [(closSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.2.2.1,hv]
      simp only [REVERSE,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,
        closSem.do_app,if_pos ok,least,if_false,word_roundtrip]
      simp
  · rcases vs with _|⟨x,vs⟩ <;> try contradiction
    cases x <;> try contradiction
    rename_i b ptr
    rcases vs with _|⟨v,vs⟩ <;> try contradiction
    cases v <;> try contradiction
    rename_i v
    cases v <;> try contradiction
    rename_i i
    cases vs <;> try contradiction
    rcases zs with _|⟨z,_|⟨u,_|zs⟩⟩ <;> simp [LIST_REL] at hr
    obtain ⟨hz,hu⟩ := hr
    cases hz; cases hu
    dsimp only [flatSem.do_app] at h
    split at h <;> try contradiction
    rename_i as ha
    have hb := lookup_byte_array ⟨hs,ha⟩
    have hws := congrArg List.reverse hw
    simp [REVERSE] at hws
    subst ws
    split at h <;> try contradiction
    rename_i hn
    have hi := num_cast (i := i) (by omega)
    simp only [I,ABS,if_neg hn] at h
    split at h <;> try contradiction
    have ok : 0 ≤ i ∧ i < (LENGTH as : Int) := by omega
    cases h
    refine ⟨.Rval [_],t1,?_,hs,And.intro v_rel.lit_word8 trivial⟩
    apply eval_op he (by simp) (by simp)
    simp only [REVERSE,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,
      closSem.do_app,hb,if_pos ok]
    rfl
  · rcases vs with _|⟨x,vs⟩ <;> try contradiction
    cases x <;> try contradiction
    rename_i b ptr
    rcases vs with _|⟨v,vs⟩ <;> try contradiction
    cases v <;> try contradiction
    rename_i v
    cases v <;> try contradiction
    rename_i i
    cases vs <;> try contradiction
    rcases zs with _|⟨z,_|⟨u,_|zs⟩⟩ <;> simp [LIST_REL] at hr
    obtain ⟨hz,hu⟩ := hr
    cases hz; cases hu
    dsimp only [flatSem.do_app] at h
    split at h <;> try contradiction
    rename_i as ha
    have hb := lookup_byte_array ⟨hs,ha⟩
    have hws := congrArg List.reverse hw
    simp [REVERSE] at hws
    subst ws
    have hc : closSem.do_app (.MemOp (.BoundsCheckByte False)) [.RefPtr b ptr,.Number i] t1 =
        .Rval (closSem.Boolv (0 ≤ i ∧ i < (LENGTH as : Int)),t1) := by
      simp [closSem.do_app,hb]
    rw [checked_two he (by simp) (by simp) hc]
    split at h
    · cases h
      rw [if_neg (by omega)]
      exact ⟨_,_,rfl,hs,v_rel.conv_some rfl (by simp)⟩
    rename_i hn
    have hi := num_cast (i := i) (by omega)
    simp only [I,ABS,if_neg hn] at h
    split at h
    · cases h
      rw [if_neg (by omega)]
      exact ⟨_,_,rfl,hs,v_rel.conv_some rfl (by simp)⟩
    have ok : 0 ≤ i ∧ i < (LENGTH as : Int) := by omega
    rw [if_pos ok]
    cases h
    refine ⟨.Rval [_],t1,?_,hs,And.intro v_rel.lit_word8 trivial⟩
    apply eval_op he (by simp) (by simp)
    simp only [REVERSE,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,
      closSem.do_app,hb,if_pos ok]
    rfl
  · rcases vs with _|⟨x,vs⟩ <;> try contradiction
    cases x <;> try contradiction
    rename_i b ptr
    rcases vs with _|⟨v,vs⟩ <;> try contradiction
    cases v <;> try contradiction
    rename_i v
    cases v <;> try contradiction
    rename_i i
    rcases vs with _|⟨x,vs⟩ <;> try contradiction
    cases x <;> try contradiction
    rename_i x
    cases x <;> try contradiction
    rename_i w
    cases vs <;> try contradiction
    rcases zs with _|⟨z,_|⟨u,_|⟨y,_|zs⟩⟩⟩ <;> simp [LIST_REL] at hr
    obtain ⟨hz,hu,hy⟩ := hr
    cases hz; cases hu; cases hy
    dsimp only [flatSem.do_app] at h
    split at h <;> try contradiction
    rename_i as ha
    have hb := lookup_byte_array ⟨hs,ha⟩
    have hws := congrArg List.reverse hw
    simp [REVERSE] at hws
    subst ws
    split at h <;> try contradiction
    rename_i hn
    have hi := num_cast (i := i) (by omega)
    simp only [I,ABS,if_neg hn] at h
    split at h <;> try contradiction
    have ok : 0 ≤ i ∧ i < (LENGTH as : Int) := by omega
    split at h <;> try contradiction
    rename_i rs hu
    cases h
    simp [semanticPrimitives.store_assign] at hu
    obtain ⟨⟨hp,_⟩,rfl⟩ := hu
    have ok' : 0 ≤ i ∧ i < (LENGTH as : Int) ∧ ∃ a : word8, (w2n w : Int) = (w2n a : Int) :=
      ⟨ok.1,ok.2,w,rfl⟩
    refine ⟨.Rval [closSem.Unit],{t1 with refs := FUPDATE t1.refs (ptr,.ByteArray (LUPDATE w (Num i) as))},?_,
      ⟨hs.1,hs.2.1,hs.2.2.1,?_,hs.2.2.2.2⟩,And.intro (early_v_rel_Unitv.mpr rfl) trivial⟩
    · rw [(closSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.2.2.1]
      simp only [he,REVERSE,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
        closSem.do_app,hb,if_pos ok',word_roundtrip]
      simp
    · intro j
      simp only [update_len,update_get _ _ _ _ hp,FLOOKUP,FUPDATE]
      by_cases hj : j = ptr
      · subst j; simp [Nat.not_le.mpr hp]
      · simp only [if_neg hj]
        exact hs.2.2.2.1 j
  · rcases vs with _|⟨x,vs⟩ <;> try contradiction
    cases x <;> try contradiction
    rename_i b ptr
    rcases vs with _|⟨v,vs⟩ <;> try contradiction
    cases v <;> try contradiction
    rename_i v
    cases v <;> try contradiction
    rename_i i
    rcases vs with _|⟨x,vs⟩ <;> try contradiction
    cases x <;> try contradiction
    rename_i x
    cases x <;> try contradiction
    rename_i w
    cases vs <;> try contradiction
    rcases zs with _|⟨z,_|⟨u,_|⟨y,_|zs⟩⟩⟩ <;> simp [LIST_REL] at hr
    obtain ⟨hz,hu,hy⟩ := hr
    cases hz; cases hu; cases hy
    dsimp only [flatSem.do_app] at h
    split at h <;> try contradiction
    rename_i as ha
    have hb := lookup_byte_array ⟨hs,ha⟩
    have hws := congrArg List.reverse hw
    simp [REVERSE] at hws
    subst ws
    have hc : closSem.do_app (.MemOp (.BoundsCheckByte False)) [.RefPtr b ptr,.Number i] t1 =
        .Rval (closSem.Boolv (0 ≤ i ∧ i < (LENGTH as : Int)),t1) := by
      simp [closSem.do_app,hb]
    rw [checked_three he (by simp) (by simp) hc]
    split at h
    · cases h
      rw [if_neg (by omega)]
      exact ⟨_,_,rfl,hs,v_rel.conv_some rfl (by simp)⟩
    rename_i hn
    have hi := num_cast (i := i) (by omega)
    simp only [I,ABS,if_neg hn] at h
    split at h
    · cases h
      rw [if_neg (by omega)]
      exact ⟨_,_,rfl,hs,v_rel.conv_some rfl (by simp)⟩
    have ok : 0 ≤ i ∧ i < (LENGTH as : Int) := by omega
    rw [if_pos ok]
    split at h <;> try contradiction
    rename_i rs hu
    cases h
    simp [semanticPrimitives.store_assign] at hu
    obtain ⟨⟨hp,_⟩,rfl⟩ := hu
    have ok' : 0 ≤ i ∧ i < (LENGTH as : Int) ∧ ∃ a : word8, (w2n w : Int) = (w2n a : Int) :=
      ⟨ok.1,ok.2,w,rfl⟩
    refine ⟨.Rval [closSem.Unit],{t1 with refs := FUPDATE t1.refs (ptr,.ByteArray (LUPDATE w (Num i) as))},?_,
      ⟨hs.1,hs.2.1,hs.2.2.1,?_,hs.2.2.2.2⟩,And.intro (early_v_rel_Unitv.mpr rfl) trivial⟩
    · rw [(closSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.2.2.1]
      simp only [he,REVERSE,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
        closSem.do_app,hb,if_pos ok',word_roundtrip]
      simp
    · intro j
      simp only [update_len,update_get _ _ _ _ hp,FLOOKUP,FUPDATE]
      by_cases hj : j = ptr
      · subst j; simp [Nat.not_le.mpr hp]
      · simp only [if_neg hj]
        exact hs.2.2.2.1 j

theorem early_op_byte_bits {κ φ : Type} {op : flatLang.op} {s1 s2 : flatSem.state κ φ}
    {vs : List flatSem.v} {res2 : semanticPrimitives.result flatSem.v flatSem.v}
    {t t1 : closSem.state κ φ} {xs : List closLang.exp} {db ws : List closSem.v}
    {tt : backend_common.tra} :
    op = .Src .Aw8subBit_unsafe ∨ op = .Src .Aw8updateBit_unsafe →
    flatSem.do_app s1 op vs = some (s2, res2) ∧ state_rel s1 t1 ∧
      closSem.evaluate (xs, db, t) = (.Rval ws, t1) ∧ LIST_REL v_rel vs (REVERSE ws) ∧
      LENGTH xs = LENGTH vs ∧ op ≠ .Src .Opapp ∧ op ≠ .Src (.ThunkOp .ForceThunk) →
    ∃ res2' t1, closSem.evaluate ([compile_op tt op xs], db, t) = (res2', t1) ∧ state_rel s2 t1 ∧
      semanticPrimitivesProps.result_rel (LIST_REL v_rel) v_rel (evaluate.list_result res2) res2' := by
  rintro (rfl|rfl) ⟨h,hs,he,hr,hl,_⟩
  all_goals
    rcases vs with _|⟨x,vs⟩ <;> try contradiction
    cases x <;> try contradiction
    rcases vs with _|⟨v,vs⟩ <;> try contradiction
    cases v <;> try contradiction
    rename_i v
    cases v <;> try contradiction
    rename_i b ptr i
    generalize hw : REVERSE ws = zs at hr
    simp only [compile_op]
  · cases vs <;> try contradiction
    rcases zs with _|⟨z,_|⟨w,_|zs⟩⟩ <;> simp [LIST_REL] at hr
    obtain ⟨hz,hw'⟩ := hr
    cases hz; cases hw'
    dsimp only [flatSem.do_app] at h
    split at h <;> try contradiction
    rename_i bytes hb
    split at h <;> try contradiction
    rename_i hi
    cases h
    refine ⟨.Rval [closSem.Boolv _],t1,?_,hs,And.intro (early_v_rel_Boolv.mpr rfl) trivial⟩
    apply eval_op he (by simp) (by simp)
    simp only [hw,closSem.do_app,lookup_byte_array ⟨hs,hb⟩,if_pos hi]
  · rcases vs with _|⟨x,_|vs⟩ <;> try contradiction
    rcases zs with _|⟨z,_|⟨w,_|⟨y,_|zs⟩⟩⟩ <;> simp [LIST_REL] at hr
    obtain ⟨hz,hw',hy⟩ := hr
    cases hz; cases hw'
    dsimp only [flatSem.do_app] at h
    split at h <;> try contradiction
    rename_i bytes hb
    split at h <;> try contradiction
    rename_i hi
    split at h <;> try contradiction
    rename_i rs ha
    cases h
    simp [semanticPrimitives.store_assign] at ha
    obtain ⟨⟨hp,_⟩,rfl⟩ := ha
    let bytes' := LUPDATE (FCP_UPDATE (Num i % 8) (x = flatSem.Boolv True) (EL (Num i / 8) bytes)) (Num i / 8) bytes
    refine ⟨.Rval [closSem.Unit],{t1 with refs := FUPDATE t1.refs (ptr,.ByteArray bytes')},?_,
      ⟨hs.1,hs.2.1,hs.2.2.1,?_,hs.2.2.2.2⟩,And.intro (early_v_rel_Unitv.mpr rfl) trivial⟩
    · rw [(closSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.2.2.1]
      obtain ⟨h1,h2,rfl|rfl⟩ := hi <;> rw [early_v_rel_Boolv] at hy <;> subst y <;>
        simp [he,hw,closSem.do_app,lookup_byte_array ⟨hs,hb⟩,h1,h2,bytes',flatSem.Boolv,closSem.Boolv,true_tag,false_tag]
    · intro j
      simp only [update_len,update_get _ _ _ _ hp,FLOOKUP,FUPDATE]
      by_cases hj : j = ptr
      · subst j; simp [Nat.not_le.mpr hp,bytes']
      · simp only [if_neg hj]
        exact hs.2.2.2.1 j

theorem early_op_byte_bits_safe {κ φ : Type} {op : flatLang.op} {s1 s2 : flatSem.state κ φ}
    {vs : List flatSem.v} {res2 : semanticPrimitives.result flatSem.v flatSem.v}
    {t t1 : closSem.state κ φ} {xs : List closLang.exp} {db ws : List closSem.v}
    {tt : backend_common.tra} :
    op = .Src .Aw8subBit ∨ op = .Src .Aw8updateBit →
    flatSem.do_app s1 op vs = some (s2, res2) ∧ state_rel s1 t1 ∧
      closSem.evaluate (xs, db, t) = (.Rval ws, t1) ∧ LIST_REL v_rel vs (REVERSE ws) ∧
      LENGTH xs = LENGTH vs ∧ op ≠ .Src .Opapp ∧ op ≠ .Src (.ThunkOp .ForceThunk) →
    ∃ res2' t1, closSem.evaluate ([compile_op tt op xs], db, t) = (res2', t1) ∧ state_rel s2 t1 ∧
      semanticPrimitivesProps.result_rel (LIST_REL v_rel) v_rel (evaluate.list_result res2) res2' := by
  rintro (rfl|rfl) ⟨h,hs,he,hr,hl,_⟩
  all_goals
    rcases vs with _|⟨x,vs⟩ <;> try contradiction
    cases x <;> try contradiction
    rcases vs with _|⟨v,vs⟩ <;> try contradiction
    cases v <;> try contradiction
    rename_i v
    cases v <;> try contradiction
    rename_i b ptr i
    generalize hw : REVERSE ws = zs at hr
    simp only [compile_op]
  · cases vs <;> try contradiction
    rcases zs with _|⟨z,_|⟨w,_|zs⟩⟩ <;> simp [LIST_REL] at hr
    obtain ⟨hz,hw'⟩ := hr
    cases hz; cases hw'
    dsimp only [flatSem.do_app] at h
    split at h <;> try contradiction
    rename_i bytes hb
    have hws := congrArg List.reverse hw
    simp [REVERSE] at hws
    subst ws
    have hc : closSem.do_app (.MemOp .BoundsCheckBit) [.RefPtr b ptr,.Number i] t1 =
        .Rval (closSem.Boolv (0 ≤ i ∧ i < 8 * (LENGTH bytes : Int)),t1) := by
      simp [closSem.do_app,lookup_byte_array ⟨hs,hb⟩]
    rw [checked_two he (by simp) (by simp) hc]
    split at h
    · rename_i hi
      rw [if_pos hi]
      cases h
      refine ⟨.Rval [closSem.Boolv _],t1,?_,hs,And.intro (early_v_rel_Boolv.mpr rfl) trivial⟩
      apply eval_op he (by simp) (by simp)
      simp only [REVERSE,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,closSem.do_app,lookup_byte_array ⟨hs,hb⟩,if_pos hi]
    · rename_i hi
      cases h
      rw [if_neg hi]
      exact ⟨_,_,rfl,hs,v_rel.conv_some rfl (by simp)⟩
  · rcases vs with _|⟨x,_|vs⟩ <;> try contradiction
    rcases zs with _|⟨z,_|⟨w,_|⟨y,_|zs⟩⟩⟩ <;> simp [LIST_REL] at hr
    obtain ⟨hz,hw',hy⟩ := hr
    cases hz; cases hw'
    dsimp only [flatSem.do_app] at h
    split at h <;> try contradiction
    rename_i bytes hb
    have hws := congrArg List.reverse hw
    simp [REVERSE] at hws
    subst ws
    have hc : closSem.do_app (.MemOp .BoundsCheckBit) [.RefPtr b ptr,.Number i] t1 =
        .Rval (closSem.Boolv (0 ≤ i ∧ i < 8 * (LENGTH bytes : Int)),t1) := by
      simp [closSem.do_app,lookup_byte_array ⟨hs,hb⟩]
    rw [checked_three he (by simp) (by simp) hc]
    split at h <;> try contradiction
    rename_i hbval
    split at h
    · rename_i hi
      rw [if_pos hi]
      split at h <;> try contradiction
      rename_i rs ha
      cases h
      simp [semanticPrimitives.store_assign] at ha
      obtain ⟨⟨hp,_⟩,rfl⟩ := ha
      let bytes' := LUPDATE (FCP_UPDATE (Num i % 8) (x = flatSem.Boolv True) (EL (Num i / 8) bytes)) (Num i / 8) bytes
      refine ⟨.Rval [closSem.Unit],{t1 with refs := FUPDATE t1.refs (ptr,.ByteArray bytes')},?_,
        ⟨hs.1,hs.2.1,hs.2.2.1,?_,hs.2.2.2.2⟩,And.intro (early_v_rel_Unitv.mpr rfl) trivial⟩
      · rw [(closSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.2.2.1]
        obtain ⟨h1,h2⟩ := hi
        rcases not_not.mp hbval with rfl|rfl <;> rw [early_v_rel_Boolv] at hy <;> subst y <;>
          simp [he,REVERSE,closSem.do_app,lookup_byte_array ⟨hs,hb⟩,h1,h2,bytes',flatSem.Boolv,closSem.Boolv,true_tag,false_tag]
      · intro j
        simp only [update_len,update_get _ _ _ _ hp,FLOOKUP,FUPDATE]
        by_cases hj : j = ptr
        · subst j; simp [Nat.not_le.mpr hp,bytes']
        · simp only [if_neg hj]
          exact hs.2.2.2.1 j
    · rename_i hi
      cases h
      rw [if_neg hi]
      exact ⟨_,_,rfl,hs,v_rel.conv_some rfl (by simp)⟩

theorem early_evaluate_CopyWord_checked_new {κ φ : Type} {source_array : Prop} {source : closSem.v}
    {s : closSem.state κ φ} {source_length len off : Int} {trace : backend_common.tra}
    {env : List closSem.v} :
    closSem.do_app (if source_array then .MemOp .Length else .BlockOp .LengthBlock) [source] s =
      .Rval (.Number source_length, s) →
    closSem.evaluate ([CopyWord_checked trace source_array True],
        .Number len :: .Number off :: source :: env, s) =
      if off < 0 ∨ len < 0 ∨ source_length < off + len then
        (.Rerr (.Rraise (.Block (runtime_exn_tag subscript_tag) [])), s)
      else
        closSem.evaluate ([closLang.exp.Op trace (.MemOp (.CopyWord True))
            [.Var trace 0, .Var trace 1, .Var trace 2]],
          .Number len :: .Number off :: source :: env, s) := by
  intro h
  let db : List closSem.v := .Number len :: .Number off :: source :: env
  have v0 : closSem.evaluate ([closLang.Var trace 0],db,s) = (.Rval [.Number len],s) :=
    eval_var (by simp [db])
  have v1 : closSem.evaluate ([closLang.Var trace 1],db,s) = (.Rval [.Number off],s) :=
    eval_var (by simp [db])
  have v2 : closSem.evaluate ([closLang.Var trace 2],db,s) = (.Rval [source],s) :=
    eval_var (by simp [db])
  have size : closSem.evaluate ([closLang.Op trace (if source_array then .MemOp .Length else .BlockOp .LengthBlock)
      [.Var trace 2]],db,s) = (.Rval [.Number source_length],s) :=
    eval_op v2 (by split <;> simp) (by split <;> simp) h
  have neg {i : Nat} {x : Int}
      (hv : closSem.evaluate ([closLang.Var trace i],db,s) = (.Rval [.Number x],s)) :
      closSem.evaluate ([closLang.Op trace (.IntOp .Less)
        [.Op trace (.IntOp (.Const 0)) [],.Var trace i]],db,s) = (.Rval [closSem.Boolv (x < 0)],s) :=
    eval_int (by simp) (eval_pair eval_const hv) rfl
  have bound : closSem.evaluate ([closLang.Op trace (.IntOp .LessEq)
      [.Op trace (if source_array then .MemOp .Length else .BlockOp .LengthBlock) [.Var trace 2],
       .Op trace (.IntOp .Add) [.Var trace 1,.Var trace 0]]],db,s) =
      (.Rval [closSem.Boolv (off + len ≤ source_length)],s) := by
    have add : closSem.evaluate ([closLang.Op trace (.IntOp .Add) [.Var trace 1,.Var trace 0]],db,s) =
        (.Rval [.Number (len + off)],s) := eval_int (by simp) (eval_pair v1 v0) rfl
    rw [Int.add_comm off]
    exact eval_int (by simp) (eval_pair size add) rfl
  simp only [CopyWord_checked,if_true,Nat.reduceSub]
  rw [eval_if (neg v1),eval_if (neg v0),eval_if bound]
  simp only [eval_subscript]
  repeat' first | rfl | split | omega

theorem early_evaluate_CopyWord_checked_write {κ φ : Type} {source_array : Prop} {source : closSem.v}
    {s : closSem.state κ φ} {source_length dstoff len off : Int} {destination : Nat}
    {destination_values : List closSem.v} {destination_flag : Prop} {trace : backend_common.tra}
    {env : List closSem.v} :
    closSem.do_app (if source_array then .MemOp .Length else .BlockOp .LengthBlock) [source] s =
        .Rval (.Number source_length, s) ∧
      FLOOKUP s.refs destination = some (.ValueArray destination_values) →
    closSem.evaluate ([CopyWord_checked trace source_array False],
        .Number dstoff :: .RefPtr destination_flag destination ::
          .Number len :: .Number off :: source :: env, s) =
      if off < 0 ∨ len < 0 ∨ source_length < off + len ∨
          dstoff < 0 ∨ Int.ofNat (LENGTH destination_values) < dstoff + len then
        (.Rerr (.Rraise (.Block (runtime_exn_tag subscript_tag) [])), s)
      else
        closSem.evaluate ([closLang.exp.Op trace (.MemOp (.CopyWord False))
            [.Var trace 0, .Var trace 1, .Var trace 2, .Var trace 3, .Var trace 4]],
          .Number dstoff :: .RefPtr destination_flag destination ::
            .Number len :: .Number off :: source :: env, s) := by
  rintro ⟨h,hd⟩
  let db : List closSem.v := .Number dstoff :: .RefPtr destination_flag destination :: .Number len :: .Number off :: source :: env
  have v0 : closSem.evaluate ([closLang.Var trace 0],db,s) = (.Rval [.Number dstoff],s) :=
    eval_var (by simp [db])
  have v1 : closSem.evaluate ([closLang.Var trace 1],db,s) = (.Rval [.RefPtr destination_flag destination],s) :=
    eval_var (by simp [db])
  have v2 : closSem.evaluate ([closLang.Var trace 2],db,s) = (.Rval [.Number len],s) :=
    eval_var (by simp [db])
  have v3 : closSem.evaluate ([closLang.Var trace 3],db,s) = (.Rval [.Number off],s) :=
    eval_var (by simp [db])
  have v4 : closSem.evaluate ([closLang.Var trace 4],db,s) = (.Rval [source],s) :=
    eval_var (by simp [db])
  have size : closSem.evaluate ([closLang.Op trace (if source_array then .MemOp .Length else .BlockOp .LengthBlock)
      [.Var trace 4]],db,s) = (.Rval [.Number source_length],s) :=
    eval_op v4 (by split <;> simp) (by split <;> simp) h
  have neg {i : Nat} {x : Int}
      (hv : closSem.evaluate ([closLang.Var trace i],db,s) = (.Rval [.Number x],s)) :
      closSem.evaluate ([closLang.Op trace (.IntOp .Less)
        [.Op trace (.IntOp (.Const 0)) [],.Var trace i]],db,s) = (.Rval [closSem.Boolv (x < 0)],s) :=
    eval_int (by simp) (eval_pair eval_const hv) rfl
  have bound : closSem.evaluate ([closLang.Op trace (.IntOp .LessEq)
      [.Op trace (if source_array then .MemOp .Length else .BlockOp .LengthBlock) [.Var trace 4],
       .Op trace (.IntOp .Add) [.Var trace 3,.Var trace 2]]],db,s) =
      (.Rval [closSem.Boolv (off + len ≤ source_length)],s) := by
    have add : closSem.evaluate ([closLang.Op trace (.IntOp .Add) [.Var trace 3,.Var trace 2]],db,s) =
        (.Rval [.Number (len + off)],s) := eval_int (by simp) (eval_pair v3 v2) rfl
    rw [Int.add_comm off]
    exact eval_int (by simp) (eval_pair size add) rfl
  have dsize : closSem.evaluate ([closLang.Op trace (.MemOp .Length) [.Var trace 1]],db,s) =
      (.Rval [.Number (Int.ofNat (LENGTH destination_values))],s) := by
    apply eval_op v1 (by simp) (by simp)
    simp [REVERSE,closSem.do_app,hd]
  have dbound : closSem.evaluate ([closLang.Op trace (.IntOp .LessEq)
      [.Op trace (.MemOp .Length) [.Var trace 1],.Op trace (.IntOp .Add) [.Var trace 2,.Var trace 0]]],db,s) =
      (.Rval [closSem.Boolv (dstoff + len ≤ Int.ofNat (LENGTH destination_values))],s) := by
    have add : closSem.evaluate ([closLang.Op trace (.IntOp .Add) [.Var trace 2,.Var trace 0]],db,s) =
        (.Rval [.Number (dstoff + len)],s) := eval_int (by simp) (eval_pair v2 v0) rfl
    exact eval_int (by simp) (eval_pair dsize add) rfl
  simp only [CopyWord_checked,if_false,Nat.reduceSub]
  rw [eval_if (neg v3),eval_if (neg v2),eval_if bound,eval_if (neg v0),eval_if dbound]
  simp only [eval_subscript]
  repeat' first | rfl | split | omega

theorem early_state_rel_value_array_update {κ φ : Type} {s : flatSem.state κ φ} {t : closSem.state κ φ}
    {pointer : Nat} {values : List flatSem.v} {target_values : List closSem.v} :
    state_rel s t ∧ pointer < LENGTH s.refs ∧ LIST_REL v_rel values target_values →
    state_rel { s with refs := LUPDATE (.Varray values) pointer s.refs }
      { t with refs := FUPDATE t.refs (pointer, .ValueArray target_values) } := by
  rintro ⟨⟨a,b,c,d,e⟩,hp,hr⟩
  refine ⟨a,b,c,?_,e⟩
  intro i
  simp only [update_len,update_get _ _ _ _ hp,FLOOKUP,FUPDATE]
  by_cases hi : i = pointer
  · subst i; simp [Nat.not_le.mpr hp]; exact hr
  · simp only [if_neg hi]
    exact d i

theorem early_op_word_copy {κ φ : Type} {op : flatLang.op} {s1 s2 : flatSem.state κ φ}
    {vs : List flatSem.v} {res2 : semanticPrimitives.result flatSem.v flatSem.v}
    {t t1 : closSem.state κ φ} {xs : List closLang.exp} {db ws : List closSem.v}
    {tt : backend_common.tra} :
    op = .Src .CopyVecVec ∨ op = .Src .CopyVecArr ∨ op = .Src .CopyArrVec ∨
      op = .Src .CopyArrArr →
    flatSem.do_app s1 op vs = some (s2, res2) ∧ state_rel s1 t1 ∧
      closSem.evaluate (xs, db, t) = (.Rval ws, t1) ∧ LIST_REL v_rel vs (REVERSE ws) ∧
      LENGTH xs = LENGTH vs ∧ op ≠ .Src .Opapp ∧ op ≠ .Src (.ThunkOp .ForceThunk) →
    ∃ res2' t1, closSem.evaluate ([compile_op tt op xs], db, t) = (res2', t1) ∧ state_rel s2 t1 ∧
      semanticPrimitivesProps.result_rel (LIST_REL v_rel) v_rel (evaluate.list_result res2) res2' := by
  rintro (rfl|rfl|rfl|rfl) ⟨h,hs,he,hr,hl,hne⟩
  all_goals
    rcases vs with _|⟨x,vs⟩ <;> try contradiction
    cases x <;> try contradiction
    first
      | rename_i flag src; guard_hyp src : Nat
      | rename_i as
    rcases vs with _|⟨x,vs⟩ <;> try contradiction
    cases x <;> try contradiction
    rename_i x
    cases x <;> try contradiction
    rename_i off
    rcases vs with _|⟨x,vs⟩ <;> try contradiction
    cases x <;> try contradiction
    rename_i x
    cases x <;> try contradiction
    rename_i len
    generalize hw : REVERSE ws = zs at hr
    simp only [compile_op]
  · cases vs <;> try contradiction
    rcases zs with _|⟨u,_|⟨v,_|⟨w,_|zs⟩⟩⟩ <;> simp [LIST_REL] at hr
    obtain ⟨hu,hv,hw'⟩ := hr
    cases hw'; cases hv; cases hu
    rename_i bs le rel
    have hab := (LIST_REL_EL as bs v_rel).mpr ⟨le,by rwa [← le]⟩
    dsimp only [flatSem.do_app] at h
    cases h
    have hws := congrArg List.reverse hw
    simp [REVERSE] at hws
    subst ws
    rw [eval_let he]
    simp only [List.cons_append,List.nil_append]
    rw [early_evaluate_CopyWord_checked_new (source_length := (LENGTH bs : Int)) (by simp [closSem.do_app]),copy_new,le]
    split
    · exact ⟨_,_,rfl,hs,v_rel.conv_some rfl (by simp)⟩
    · rename_i good
      have hr' := rel_take (rel_drop hab (Num off)) (Num len)
      obtain ⟨n,r⟩ := (LIST_REL_EL ..).mp hr'
      refine ⟨.Rval [.Block 0 _],t1,?_,hs,And.intro (v_rel.vectorv n (by rwa [n])) trivial⟩
      apply eval_op vars3 (by simp) (by simp)
      simp only [REVERSE,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
        closSem.do_app,if_true,copy_new,if_neg good]
  · rcases vs with _|⟨x,vs⟩ <;> try contradiction
    cases x <;> try contradiction
    rename_i df dst
    rcases vs with _|⟨x,vs⟩ <;> try contradiction
    cases x <;> try contradiction
    rename_i x
    cases x <;> try contradiction
    rename_i dstoff
    cases vs <;> try contradiction
    rcases zs with _|⟨u,_|⟨v,_|⟨w,_|⟨q,_|⟨p,_|zs⟩⟩⟩⟩⟩ <;> simp [LIST_REL] at hr
    obtain ⟨hu,hv,hw',hq,hp⟩ := hr
    cases hp; cases hq; cases hw'; cases hv; cases hu
    rename_i bs le rel
    have hab := (LIST_REL_EL as bs v_rel).mpr ⟨le,by rwa [← le]⟩
    dsimp only [flatSem.do_app] at h
    split at h <;> try contradiction
    rename_i ds hd
    obtain ⟨es,he',hde⟩ := lookup_array ⟨hs,hd⟩
    have ld := ((LIST_REL_EL ..).mp hde).1
    have hws := congrArg List.reverse hw
    simp [REVERSE] at hws
    subst ws
    rw [eval_let he]
    simp only [List.cons_append,List.nil_append]
    rw [early_evaluate_CopyWord_checked_write (source_length := (LENGTH bs : Int))
      ⟨by simp [closSem.do_app],he'⟩]
    rw [copy_write,le,ld] at h
    simp only [Int.ofNat_eq_natCast]
    split
    · rename_i bad
      rw [if_pos bad] at h
      cases h
      exact ⟨_,_,rfl,hs,v_rel.conv_some rfl (by simp)⟩
    · rename_i good
      rw [if_neg good] at h
      dsimp only at h
      split at h <;> try contradiction
      rename_i rs ha
      cases h
      simp [semanticPrimitives.store_assign,-List.append_assoc] at ha
      obtain ⟨⟨hp,_⟩,rfl⟩ := ha
      have hr' := rel_append (rel_append (rel_take hde (Num dstoff)) (rel_take (rel_drop hab (Num off)) (Num len)))
        (rel_drop hde (Num (dstoff+len)))
      refine ⟨.Rval [closSem.Unit],_,?_,early_state_rel_value_array_update ⟨hs,hp,hr'⟩,
        And.intro (early_v_rel_Unitv.mpr rfl) trivial⟩
      apply eval_store vars5 (by simp) (by simp)
      simp only [REVERSE,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
        closSem.do_app,if_false,he',copy_write,if_neg good]
  · cases vs <;> try contradiction
    rcases zs with _|⟨u,_|⟨v,_|⟨w,_|zs⟩⟩⟩ <;> simp [LIST_REL] at hr
    obtain ⟨hu,hv,hw'⟩ := hr
    cases hw'; cases hv; cases hu
    dsimp only [flatSem.do_app] at h
    split at h <;> try contradiction
    rename_i as ha
    obtain ⟨bs,hb,hab⟩ := lookup_array ⟨hs,ha⟩
    have le := ((LIST_REL_EL ..).mp hab).1
    cases h
    have hws := congrArg List.reverse hw
    simp [REVERSE] at hws
    subst ws
    rw [eval_let he]
    simp only [List.cons_append,List.nil_append]
    rw [early_evaluate_CopyWord_checked_new (source_length := (LENGTH bs : Int)) (by simp [closSem.do_app,hb]),copy_new,le]
    split
    · exact ⟨_,_,rfl,hs,v_rel.conv_some rfl (by simp)⟩
    · rename_i good
      have hr' := rel_take (rel_drop hab (Num off)) (Num len)
      obtain ⟨n,r⟩ := (LIST_REL_EL ..).mp hr'
      refine ⟨.Rval [.Block 0 _],t1,?_,hs,And.intro (v_rel.vectorv n (by rwa [n])) trivial⟩
      apply eval_op vars3 (by simp) (by simp)
      simp only [REVERSE,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
        closSem.do_app,hb,if_true,copy_new,if_neg good]
  · rcases vs with _|⟨x,vs⟩ <;> try contradiction
    cases x <;> try contradiction
    rename_i df dst
    rcases vs with _|⟨x,vs⟩ <;> try contradiction
    cases x <;> try contradiction
    rename_i x
    cases x <;> try contradiction
    rename_i dstoff
    cases vs <;> try contradiction
    rcases zs with _|⟨u,_|⟨v,_|⟨w,_|⟨q,_|⟨p,_|zs⟩⟩⟩⟩⟩ <;> simp [LIST_REL] at hr
    obtain ⟨hu,hv,hw',hq,hp⟩ := hr
    cases hp; cases hq; cases hw'; cases hv; cases hu
    dsimp only [flatSem.do_app] at h
    split at h <;> try contradiction
    rename_i as ds ha hd
    obtain ⟨bs,hb,hab⟩ := lookup_array ⟨hs,ha⟩
    have le := ((LIST_REL_EL ..).mp hab).1
    obtain ⟨es,he',hde⟩ := lookup_array ⟨hs,hd⟩
    have ld := ((LIST_REL_EL ..).mp hde).1
    have hws := congrArg List.reverse hw
    simp [REVERSE] at hws
    subst ws
    rw [eval_let he]
    simp only [List.cons_append,List.nil_append]
    rw [early_evaluate_CopyWord_checked_write (source_length := (LENGTH bs : Int))
      ⟨by simp [closSem.do_app,hb],he'⟩]
    rw [copy_write,le,ld] at h
    simp only [Int.ofNat_eq_natCast]
    split
    · rename_i bad
      rw [if_pos bad] at h
      cases h
      exact ⟨_,_,rfl,hs,v_rel.conv_some rfl (by simp)⟩
    · rename_i good
      rw [if_neg good] at h
      dsimp only at h
      split at h <;> try contradiction
      rename_i rs ha
      cases h
      simp [semanticPrimitives.store_assign,-List.append_assoc] at ha
      obtain ⟨⟨hp,_⟩,rfl⟩ := ha
      have hr' := rel_append (rel_append (rel_take hde (Num dstoff)) (rel_take (rel_drop hab (Num off)) (Num len)))
        (rel_drop hde (Num (dstoff+len)))
      refine ⟨.Rval [closSem.Unit],_,?_,early_state_rel_value_array_update ⟨hs,hp,hr'⟩,
        And.intro (early_v_rel_Unitv.mpr rfl) trivial⟩
      apply eval_store vars5 (by simp) (by simp)
      simp only [REVERSE,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
        closSem.do_app,hb,if_false,he',copy_write,if_neg good]

theorem early_op_byte_copy {κ φ : Type} {op : flatLang.op} {s1 s2 : flatSem.state κ φ}
    {vs : List flatSem.v} {res2 : semanticPrimitives.result flatSem.v flatSem.v}
    {t t1 : closSem.state κ φ} {xs : List closLang.exp} {db ws : List closSem.v}
    {tt : backend_common.tra} :
    op = .Src .CopyStrAw8 ∨ op = .Src .CopyAw8Str ∨ op = .Src .CopyAw8Aw8 ∨
      op = .Src .CopyStrStr ∨ op = .Src .XorAw8Str_unsafe →
    flatSem.do_app s1 op vs = some (s2, res2) ∧ state_rel s1 t1 ∧
      closSem.evaluate (xs, db, t) = (.Rval ws, t1) ∧ LIST_REL v_rel vs (REVERSE ws) ∧
      LENGTH xs = LENGTH vs ∧ op ≠ .Src .Opapp ∧ op ≠ .Src (.ThunkOp .ForceThunk) →
    ∃ res2' t1, closSem.evaluate ([compile_op tt op xs], db, t) = (res2', t1) ∧ state_rel s2 t1 ∧
      semanticPrimitivesProps.result_rel (LIST_REL v_rel) v_rel (evaluate.list_result res2) res2' := by
  rintro (rfl|rfl|rfl|rfl|rfl) ⟨h,hs,he,hr,hl,hne⟩
  all_goals
    generalize hw : REVERSE ws = zs at hr
    simp only [compile_op]
  case inr.inr.inr.inr =>
    rcases vs with _|⟨x,vs⟩ <;> try contradiction
    cases x <;> try contradiction
    rename_i flag dst
    rcases vs with _|⟨x,vs⟩ <;> try contradiction
    cases x <;> try contradiction
    rename_i x
    cases x <;> try contradiction
    cases vs <;> try contradiction
    rcases zs with _|⟨u,_|⟨v,_|zs⟩⟩ <;> simp [LIST_REL] at hr
    obtain ⟨hu,hv⟩ := hr
    cases hu; cases hv
    dsimp only [flatSem.do_app] at h
    split at h <;> try contradiction
    rename_i ds hd
    split at h <;> try contradiction
    rename_i bytes hx
    split at h <;> try contradiction
    rename_i rs ha
    cases h
    simp [semanticPrimitives.store_assign] at ha
    obtain ⟨⟨hp,_⟩,rfl⟩ := ha
    refine ⟨.Rval [closSem.Unit],{t1 with refs := FUPDATE t1.refs (dst,.ByteArray bytes)},?_,
      ⟨hs.1,hs.2.1,hs.2.2.1,?_,hs.2.2.2.2⟩,And.intro (early_v_rel_Unitv.mpr rfl) trivial⟩
    · apply eval_store he (by simp) (by simp)
      simp only [hw,closSem.do_app,lookup_byte_array ⟨hs,hd⟩,hx]
    · intro j
      simp only [update_len,update_get _ _ _ _ hp,FLOOKUP,FUPDATE]
      by_cases hj : j = dst
      · subst j; simp [Nat.not_le.mpr hp]
      · simp only [if_neg hj]
        exact hs.2.2.2.1 j
  all_goals
    rcases vs with _|⟨x,vs⟩ <;> try contradiction
    cases x <;> try contradiction
    first
      | rename_i flag src; guard_hyp src : Nat
      | rename_i x; cases x <;> try contradiction
        rename_i str
    rcases vs with _|⟨x,vs⟩ <;> try contradiction
    cases x <;> try contradiction
    rename_i x
    cases x <;> try contradiction
    rename_i off
    rcases vs with _|⟨x,vs⟩ <;> try contradiction
    cases x <;> try contradiction
    rename_i x
    cases x <;> try contradiction
    rename_i len
  · rcases vs with _|⟨x,vs⟩ <;> try contradiction
    cases x <;> try contradiction
    rename_i df dst
    rcases vs with _|⟨x,vs⟩ <;> try contradiction
    cases x <;> try contradiction
    rename_i x
    cases x <;> try contradiction
    rename_i dstoff
    cases vs <;> try contradiction
    rcases zs with _|⟨u,_|⟨v,_|⟨w,_|⟨q,_|⟨p,_|zs⟩⟩⟩⟩⟩ <;> simp [LIST_REL] at hr
    obtain ⟨hu,hv,hw',hq,hp⟩ := hr
    cases hp; cases hq; cases hw'; cases hv; cases hu
    dsimp only [flatSem.do_app] at h
    split at h <;> try contradiction
    rename_i ds hd
    have hb : LENGTH (MAP (n2w ∘ ORD) (explode str) : List word8) = LENGTH (explode str) := by simp [MAP,LENGTH]
    have hd' := lookup_byte_array ⟨hs,hd⟩
    have hws := congrArg List.reverse hw
    simp [REVERSE] at hws
    subst ws
    rw [eval_let he]
    simp only [List.cons_append,List.nil_append]
    have hc (i : Int) : closSem.do_app (.MemOp (.BoundsCheckByte True)) [.ByteVector (MAP (n2w ∘ ORD) (explode str)),.Number i] t1 =
        .Rval (closSem.Boolv (0 ≤ i ∧ i ≤ (LENGTH (explode str) : Int)),t1) := by
      simp only [closSem.do_app,hb,if_true]
    have witness : closSem.smallnum_witness_length t1.refs (.ByteVector (MAP (n2w ∘ ORD) (explode str))) =
        some (32 * LENGTH (explode str)) := by simp only [closSem.smallnum_witness_length,hb]
    rw [bytes_write hc witness hd']
    rw [copy_write,show LENGTH (semanticPrimitives.ws_to_chars ds) = LENGTH ds from by simp [semanticPrimitives.ws_to_chars,LENGTH,MAP]] at h
    split
    · rename_i bad
      rw [if_pos bad] at h
      cases h
      exact ⟨_,_,rfl,hs,v_rel.conv_some rfl (by simp)⟩
    · rename_i good
      rw [if_neg good] at h
      dsimp only at h
      split at h <;> try contradiction
      rename_i rs hassign
      cases h
      simp [semanticPrimitives.store_assign,-List.append_assoc] at hassign
      obtain ⟨⟨hp,_⟩,rfl⟩ := hassign
      rw [bytes_write_map,map_slice]
      let bytes := TAKE (Num dstoff) ds ++ TAKE (Num len) (DROP (Num off) (MAP (n2w ∘ ORD) (explode str) : List word8)) ++ DROP (Num (dstoff+len)) ds
      refine ⟨.Rval [closSem.Unit],{t1 with refs := FUPDATE t1.refs (dst,.ByteArray bytes)},?_,
        ⟨hs.1,hs.2.1,hs.2.2.1,?_,hs.2.2.2.2⟩,And.intro (early_v_rel_Unitv.mpr rfl) trivial⟩
      · apply eval_store vars5 (by simp) (by simp)
        simp only [REVERSE,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
          closSem.do_app,if_false,hd',copy_write,hb,if_neg good,bytes]
      · intro j
        simp only [update_len,update_get _ _ _ _ hp,FLOOKUP,FUPDATE]
        by_cases hj : j = dst
        · subst j; simp [Nat.not_le.mpr hp,bytes]
        · simp only [if_neg hj]
          exact hs.2.2.2.1 j
  · cases vs <;> try contradiction
    rcases zs with _|⟨u,_|⟨v,_|⟨w,_|zs⟩⟩⟩ <;> simp [LIST_REL] at hr
    obtain ⟨hu,hv,hw'⟩ := hr
    cases hw'; cases hv; cases hu
    dsimp only [flatSem.do_app] at h
    split at h <;> try contradiction
    rename_i as ha
    have hb := lookup_byte_array ⟨hs,ha⟩
    cases h
    have hws := congrArg List.reverse hw
    simp [REVERSE] at hws
    subst ws
    rw [eval_let he]
    simp only [List.cons_append,List.nil_append]
    have hc (i : Int) : closSem.do_app (.MemOp (.BoundsCheckByte True)) [.RefPtr flag src,.Number i] t1 =
        .Rval (closSem.Boolv (0 ≤ i ∧ i ≤ (LENGTH as : Int)),t1) := by
      simp only [closSem.do_app,hb,if_true]
    have witness : closSem.smallnum_witness_length t1.refs (.RefPtr flag src) =
        some (32 * LENGTH as) := by simp only [closSem.smallnum_witness_length,hb]
    rw [bytes_new hc witness,copy_new]
    split
    · exact ⟨_,_,rfl,hs,v_rel.conv_some rfl (by simp)⟩
    · rename_i good
      refine ⟨.Rval [_],t1,?_,hs,And.intro v_rel.lit_str trivial⟩
      apply eval_op vars3 (by simp) (by simp)
      simp only [REVERSE,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
        closSem.do_app,if_true,copy_new,hb,if_neg good,mlstring.explode_implode,map_ws_chars]
  · rcases vs with _|⟨x,vs⟩ <;> try contradiction
    cases x <;> try contradiction
    rename_i df dst
    rcases vs with _|⟨x,vs⟩ <;> try contradiction
    cases x <;> try contradiction
    rename_i x
    cases x <;> try contradiction
    rename_i dstoff
    cases vs <;> try contradiction
    rcases zs with _|⟨u,_|⟨v,_|⟨w,_|⟨q,_|⟨p,_|zs⟩⟩⟩⟩⟩ <;> simp [LIST_REL] at hr
    obtain ⟨hu,hv,hw',hq,hp⟩ := hr
    cases hp; cases hq; cases hw'; cases hv; cases hu
    dsimp only [flatSem.do_app] at h
    split at h <;> try contradiction
    rename_i as ds ha hd
    have hb := lookup_byte_array ⟨hs,ha⟩
    have hd' := lookup_byte_array ⟨hs,hd⟩
    have hws := congrArg List.reverse hw
    simp [REVERSE] at hws
    subst ws
    rw [eval_let he]
    simp only [List.cons_append,List.nil_append]
    have hc (i : Int) : closSem.do_app (.MemOp (.BoundsCheckByte True)) [.RefPtr flag src,.Number i] t1 =
        .Rval (closSem.Boolv (0 ≤ i ∧ i ≤ (LENGTH as : Int)),t1) := by
      simp only [closSem.do_app,hb,if_true]
    have witness : closSem.smallnum_witness_length t1.refs (.RefPtr flag src) =
        some (32 * LENGTH as) := by simp only [closSem.smallnum_witness_length,hb]
    rw [bytes_write hc witness hd']
    rw [copy_write] at h
    split
    · rename_i bad
      rw [if_pos bad] at h
      cases h
      exact ⟨_,_,rfl,hs,v_rel.conv_some rfl (by simp)⟩
    · rename_i good
      rw [if_neg good] at h
      dsimp only at h
      split at h <;> try contradiction
      rename_i rs hassign
      cases h
      simp [semanticPrimitives.store_assign,-List.append_assoc] at hassign
      obtain ⟨⟨hp,_⟩,rfl⟩ := hassign
      let bytes := TAKE (Num dstoff) ds ++ TAKE (Num len) (DROP (Num off) as) ++ DROP (Num (dstoff+len)) ds
      refine ⟨.Rval [closSem.Unit],{t1 with refs := FUPDATE t1.refs (dst,.ByteArray bytes)},?_,
        ⟨hs.1,hs.2.1,hs.2.2.1,?_,hs.2.2.2.2⟩,And.intro (early_v_rel_Unitv.mpr rfl) trivial⟩
      · apply eval_store vars5 (by simp) (by simp)
        simp only [REVERSE,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
          closSem.do_app,if_false,hd',copy_write,hb,if_neg good,bytes]
      · intro j
        simp only [update_len,update_get _ _ _ _ hp,FLOOKUP,FUPDATE]
        by_cases hj : j = dst
        · subst j; simp [Nat.not_le.mpr hp,bytes]
        · simp only [if_neg hj]
          exact hs.2.2.2.1 j
  · cases vs <;> try contradiction
    rcases zs with _|⟨u,_|⟨v,_|⟨w,_|zs⟩⟩⟩ <;> simp [LIST_REL] at hr
    obtain ⟨hu,hv,hw'⟩ := hr
    cases hw'; cases hv; cases hu
    dsimp only [flatSem.do_app] at h
    have hb : LENGTH (MAP (n2w ∘ ORD) (explode str) : List word8) = LENGTH (explode str) := by simp [MAP,LENGTH]
    cases h
    have hws := congrArg List.reverse hw
    simp [REVERSE] at hws
    subst ws
    rw [eval_let he]
    simp only [List.cons_append,List.nil_append]
    have hc (i : Int) : closSem.do_app (.MemOp (.BoundsCheckByte True)) [.ByteVector (MAP (n2w ∘ ORD) (explode str)),.Number i] t1 =
        .Rval (closSem.Boolv (0 ≤ i ∧ i ≤ (LENGTH (explode str) : Int)),t1) := by
      simp only [closSem.do_app,hb,if_true]
    have witness : closSem.smallnum_witness_length t1.refs (.ByteVector (MAP (n2w ∘ ORD) (explode str))) =
        some (32 * LENGTH (explode str)) := by simp only [closSem.smallnum_witness_length,hb]
    rw [bytes_new hc witness,copy_new]
    split
    · exact ⟨_,_,rfl,hs,v_rel.conv_some rfl (by simp)⟩
    · rename_i good
      refine ⟨.Rval [_],t1,?_,hs,And.intro v_rel.lit_str trivial⟩
      apply eval_op vars3 (by simp) (by simp)
      simp only [REVERSE,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
        closSem.do_app,if_true,copy_new,hb,if_neg good,mlstring.explode_implode,map_slice]

theorem early_do_cmp_v_rel :
    (∀ (v1 v2 : flatSem.v) (x1 x2 : closSem.v) (n : Int),
      v_rel v1 x1 ∧ v_rel v2 x2 ∧ flatSem.do_cmp v1 v2 = .Cmp_val n →
      closSem.do_cmp x1 x2 = .Cmp_val n) ∧
    (∀ (v1 v2 : List flatSem.v) (x1 x2 : List closSem.v) (n : Int),
      LIST_REL v_rel v1 x1 ∧ LIST_REL v_rel v2 x2 ∧ flatSem.do_cmp_list v1 v2 = .Cmp_val n →
      closSem.do_cmp_list x1 x2 = .Cmp_val n) := by
  have nul {α β : Type} {a : List α} {b : List β} (h : LENGTH a = LENGTH b) : NULL b ↔ NULL a := by
    cases a <;> cases b <;> simp [NULL] at h ⊢
  have tagcmp (a b : Nat) :
      semanticPrimitives.compare_int (runtime_ctor_tag a) (runtime_ctor_tag b) =
        semanticPrimitives.compare_int a b := by
    simp [semanticPrimitives.compare_int,runtime_ctor_tag_lt]
  have both (k : Nat) :
      (∀ (v1 v2 : flatSem.v) (x1 x2 : closSem.v) (n : Int), sizeOf v1 < k →
        v_rel v1 x1 ∧ v_rel v2 x2 ∧ flatSem.do_cmp v1 v2 = .Cmp_val n →
        closSem.do_cmp x1 x2 = .Cmp_val n) ∧
      (∀ (v1 v2 : List flatSem.v) (x1 x2 : List closSem.v) (n : Int), sizeOf v1 < k →
        LIST_REL v_rel v1 x1 ∧ LIST_REL v_rel v2 x2 ∧ flatSem.do_cmp_list v1 v2 = .Cmp_val n →
        closSem.do_cmp_list x1 x2 = .Cmp_val n) := by
    induction k with
    | zero => constructor <;> intros <;> omega
    | succ k ih =>
      constructor
      · rintro v w x y n hk ⟨hx,hy,h⟩
        cases v <;> cases w <;> try contradiction
        case Litv.Litv =>
          cases hx <;> cases hy <;> try contradiction
          all_goals simp only [closSem.do_cmp,bytes_to_mlstring_explode] <;> exact h
        case Loc.Loc => cases hx; cases hy; exact h
        case Vectorv.Vectorv as bs =>
          cases hx; rename_i xs lx rx
          cases hy; rename_i ys ly ry
          simp only [flatSem.do_cmp] at h
          simp [closSem.do_cmp,← lx,← ly,is_exn_tag]
          split at h
          · rename_i he
            rw [if_pos he]
            exact ih.2 as bs xs ys n (by simp at hk; omega) ⟨(LIST_REL_EL ..).mpr ⟨lx,by rwa [← lx]⟩,
              (LIST_REL_EL ..).mpr ⟨ly,by rwa [← ly]⟩,h⟩
          · rename_i he
            rw [if_neg he]; exact h
        case Conv.Conv a as b bs =>
          simp only [flatSem.do_cmp] at h
          split at h <;> try contradiction
          rename_i ht
          have recList (xs ys : List closSem.v) (lx : LENGTH as = LENGTH xs)
              (rx : ∀ i, i < LENGTH as → v_rel (EL i as) (EL i xs))
              (ly : LENGTH bs = LENGTH ys) (ry : ∀ i, i < LENGTH bs → v_rel (EL i bs) (EL i ys))
              (hc : flatSem.do_cmp_list as bs = .Cmp_val n) :=
            ih.2 as bs xs ys n (by simp at hk; omega) ⟨(LIST_REL_EL ..).mpr ⟨lx,by rwa [← lx]⟩,
              (LIST_REL_EL ..).mpr ⟨ly,by rwa [← ly]⟩,hc⟩
          rcases a with _|⟨i,r⟩ <;> rcases b with _|⟨j,s⟩ <;> simp [flatSem.ctor_same_type] at ht
          · cases hx; rename_i xs lx rx
            cases hy; rename_i ys ly ry
            simp [closSem.do_cmp,← lx,← ly,is_exn_tag,flatSem.ctor_same_type] at h ⊢
            split at h <;> rename_i he
            · rw [if_pos he]; exact recList xs ys lx rx ly ry h
            · rw [if_neg he]; exact h
          · subst s
            cases hx; rename_i xs lx rx
            cases hy; rename_i ys ly ry
            have eq : encode_ctor_tag i r = encode_ctor_tag j r ↔ i = j := by simp [flatLang.encode_ctor_tag_eq]
            simp only [closSem.do_cmp,eq,← lx,← ly,nul lx,nul ly]
            simp only [Option.some.injEq,Prod.mk.injEq,and_true,flatSem.ctor_same_type] at h
            split at h <;> rename_i he
            · rw [if_pos he]; exact recList xs ys lx rx ly ry h
            · rw [if_neg he]
              cases r <;> simp [encode_ctor_tag,is_exn_tag_exn,is_exn_tag_ctor,tagcmp] at h ⊢ <;> exact h
        all_goals cases hx <;> cases hy <;> exact h
      · rintro as bs xs ys n hk ⟨hx,hy,h⟩
        cases as <;> cases bs <;> cases xs <;> cases ys <;> simp [LIST_REL] at hx hy
        all_goals try exact h
        rename_i a as b bs x xs y ys
        simp only [flatSem.do_cmp_list] at h
        split at h <;> try contradiction
        rename_i m hm
        rw [closSem.do_cmp_list,ih.1 a b x y m (by simp at hk; omega) ⟨hx.1,hy.1,hm⟩]
        dsimp only
        split at h <;> rename_i he
        · rw [if_pos he]
          exact ih.2 as bs xs ys n (by simp at hk; omega) ⟨hx.2,hy.2,h⟩
        · rw [if_neg he]; exact h
  exact ⟨fun a b x y n => (both (sizeOf a+1)).1 a b x y n (by omega),
    fun a b x y n => (both (sizeOf a+1)).2 a b x y n (by omega)⟩

theorem early_op_eq_gc {κ φ : Type} {op : flatLang.op} {s1 s2 : flatSem.state κ φ}
    {vs : List flatSem.v} {res2 : semanticPrimitives.result flatSem.v flatSem.v}
    {t t1 : closSem.state κ φ} {xs : List closLang.exp} {db ws : List closSem.v}
    {tt : backend_common.tra} :
    op = .Src .PtrEq ∨ op = .Src .ConfigGC ∨ op = .Src .Equality ∨ op = .Src .PolyCompare →
    flatSem.do_app s1 op vs = some (s2, res2) ∧ state_rel s1 t1 ∧
      closSem.evaluate (xs, db, t) = (.Rval ws, t1) ∧ LIST_REL v_rel vs (REVERSE ws) ∧
      LENGTH xs = LENGTH vs ∧ op ≠ .Src .Opapp ∧ op ≠ .Src (.ThunkOp .ForceThunk) →
    ∃ res2' t1, closSem.evaluate ([compile_op tt op xs], db, t) = (res2', t1) ∧ state_rel s2 t1 ∧
      semanticPrimitivesProps.result_rel (LIST_REL v_rel) v_rel (evaluate.list_result res2) res2' := by
  rintro (rfl|rfl|rfl|rfl) ⟨h,hs,he,hr,hl,_⟩ <;>
    generalize hw : REVERSE ws = zs at hr <;> simp only [compile_op]
  case inr.inl =>
    rcases vs with _|⟨x,vs⟩ <;> try contradiction
    cases x <;> try contradiction
    rename_i x
    cases x <;> try contradiction
    rcases vs with _|⟨y,vs⟩ <;> try contradiction
    cases y <;> try contradiction
    rename_i y
    cases y <;> try contradiction
    cases vs <;> try contradiction
    rcases zs with _|⟨z,_|⟨w,_|zs⟩⟩ <;> simp [LIST_REL] at hr
    obtain ⟨hz,hw'⟩ := hr
    cases hz; cases hw'
    dsimp only [flatSem.do_app] at h
    cases h
    refine ⟨.Rval [closSem.Unit],t1,?_,hs,And.intro (early_v_rel_Unitv.mpr rfl) trivial⟩
    apply eval_op he (by simp) (by simp)
    rw [hw]; rfl
  all_goals
    rcases vs with _|⟨x,_|⟨y,_|vs⟩⟩ <;> try contradiction
    rcases zs with _|⟨z,_|⟨w,_|zs⟩⟩ <;> simp [LIST_REL] at hr
    dsimp only [flatSem.do_app] at h
    split at h <;> try contradiction
    rename_i n hn
    cases h
    have cmp := early_do_cmp_v_rel.1 x y z w n ⟨hr.1,hr.2,hn⟩
  · obtain ⟨ma,ff,cl,st,gl,gg,ic,ptr⟩ := hs
    refine ⟨.Rval [closSem.Boolv _],
      {t1 with ptr_eq_oracle := UPDATE 0 (shift_seq 1 (t1.ptr_eq_oracle 0)) t1.ptr_eq_oracle},?_,
      ⟨ma,ff,cl,st,gl,gg,ic,by simp [ptr]⟩,And.intro (early_v_rel_Boolv.mpr rfl) trivial⟩
    rw [(closSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.2.2.1]
    simp [he,hw,closSem.do_app,cmp,ptr]
  · refine ⟨.Rval [closSem.Boolv _],t1,?_,hs,And.intro (early_v_rel_Boolv.mpr rfl) trivial⟩
    apply eval_op he (by simp) (by simp)
    simp [hw,closSem.do_app,cmp]
  · refine ⟨.Rval [.Number _],t1,?_,hs,And.intro v_rel.lit_int trivial⟩
    apply eval_op he (by simp) (by simp)
    simp [hw,closSem.do_app,cmp]

theorem early_v_rel_v_to_char_list :
    ∀ (x : flatSem.v) (ls : string) (y : closSem.v),
      flatSem.v_to_char_list x = some ls ∧ v_rel x y →
      closSem.v_to_list y = some (MAP (closSem.v.Number ∘ int_of_num) (MAP ORD ls)) := by
  intro x
  induction x using flatSem.v_to_char_list.induct
  all_goals simp_all [flatSem.v_to_char_list,OPTION_MAP]
  · intro ls y h hv
    subst ls
    cases hv with
    | conv_some hl hr =>
      have := List.length_eq_zero_iff.mp hl.symm
      subst_vars
      simp [closSem.v_to_list,encode_ctor_tag,runtime_ctor_tag,nil_tag,MAP]
  · rename_i c t a b he ih
    intro ls y h hv
    cases hb : flatSem.v_to_char_list b <;> simp [hb] at h
    subst ls
    cases hv with
    | @conv_some _ ws _ _ hl hr =>
      rcases ws with _|⟨u,_|⟨v,_|ws⟩⟩ <;> simp at hl
      all_goals try omega
      have ht := ih _ v hb (hr 1 (by simp))
      have hu : v_rel (.Litv (.Char a)) u := hr 0 (by simp)
      cases hu
      simp [closSem.v_to_list,encode_ctor_tag,runtime_ctor_tag,cons_tag,ht,MAP,int_of_num]

theorem early_op_str {κ φ : Type} {op : flatLang.op} {s1 s2 : flatSem.state κ φ}
    {vs : List flatSem.v} {res2 : semanticPrimitives.result flatSem.v flatSem.v}
    {t t1 : closSem.state κ φ} {xs : List closLang.exp} {db ws : List closSem.v}
    {tt : backend_common.tra} :
    op = .Src .Explode ∨ op = .Src .Implode ∨ op = .Src .Strlen ∨ op = .Src .Strsub ∨
      op = .Src .Strcat →
    flatSem.do_app s1 op vs = some (s2, res2) ∧ state_rel s1 t1 ∧
      closSem.evaluate (xs, db, t) = (.Rval ws, t1) ∧ LIST_REL v_rel vs (REVERSE ws) ∧
      LENGTH xs = LENGTH vs ∧ op ≠ .Src .Opapp ∧ op ≠ .Src (.ThunkOp .ForceThunk) →
    ∃ res2' t1, closSem.evaluate ([compile_op tt op xs], db, t) = (res2', t1) ∧ state_rel s2 t1 ∧
      semanticPrimitivesProps.result_rel (LIST_REL v_rel) v_rel (evaluate.list_result res2) res2' := by
  rintro hop ⟨h,hs,he,hr,hl,_⟩
  have choose {α : Type} (P : α → Prop) (a : α) (ha : P a) (hu : ∀ b, P b → b = a) :
      option_some P = some a := by
    unfold option_some
    rw [dif_pos (show ∃ x, P x from ⟨a,ha⟩)]
    congr 1
    exact hu _ (Classical.epsilon_spec ⟨a,ha⟩)
  have inj {α β : Type} (f : α → β) (hi : ∀ x y, f x = f y → x = y) {as bs : List α}
      (he : MAP f as = MAP f bs) : as = bs := by
    induction as generalizing bs with
    | nil => cases bs <;> simp_all [MAP]
    | cons x as ih =>
      cases bs <;> simp [MAP] at he
      rw [hi _ _ he.1,ih he.2]
  have inv (c : char) : w2n (n2w (ORD c) : word8) = ORD c := by
    change (BitVec.ofNat (dimindex (Fin 8)) (ORD c)).toNat = ORD c
    rw [BitVec.toNat_ofNat,Aux.dimindex_8,Nat.mod_eq_of_lt (show ORD c < 2 ^ 8 from c.val.isLt)]
  generalize hw : REVERSE ws = zs at hr
  rcases hop with rfl|rfl|rfl|rfl|rfl <;> simp only [compile_op]
  · rcases vs with _|⟨x,_|vs⟩ <;> try contradiction
    rcases zs with _|⟨y,_|zs⟩ <;> simp [LIST_REL] at hr
    cases x <;> try contradiction
    rename_i x
    cases x <;> try contradiction
    rename_i str
    cases hr
    dsimp only [flatSem.do_app] at h
    cases h
    refine ⟨.Rval [_],t1,?_,hs,And.intro (IMP_v_rel_to_list _
      (MAP (fun c => closSem.Number (ORD c : Int)) (explode str)) ?_) trivial⟩
    · apply eval_op he (by simp) (by simp)
      simp [hw,closSem.do_app,MAP,List.map_map,Function.comp_def,inv]
    · generalize explode str = cs
      induction cs with
      | nil => trivial
      | cons c cs ih => exact And.intro v_rel.lit_char ih
  · rcases vs with _|⟨x,_|vs⟩ <;> try contradiction
    rcases zs with _|⟨y,_|zs⟩ <;> simp [LIST_REL] at hr
    dsimp only [flatSem.do_app] at h
    split at h <;> try contradiction
    rename_i cs hc
    cases h
    have hc' := early_v_rel_v_to_char_list _ _ _ ⟨hc,hr⟩
    refine ⟨.Rval [_],t1,?_,hs,And.intro v_rel.lit_str trivial⟩
    apply eval_op he (by simp) (by simp)
    simp only [hw,closSem.do_app]
    rw [choose _ (MAP ORD cs)]
    · simp [mlstring.explode_implode,MAP]
    · refine ⟨hc',?_⟩
      rw [every_iff]
      intro n hn
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp hn
      exact c.val.isLt
    · rintro ns ⟨hn,_⟩
      have eq := Option.some.inj (hn.symm.trans hc')
      exact inj (fun n : Nat => closSem.Number (n : Int)) (by intro x y h; exact Int.ofNat_inj.mp (closSem.v.Number.inj h)) eq
  · rcases vs with _|⟨v,vs⟩ <;> try contradiction
    cases v <;> try contradiction
    rename_i v
    cases v <;> try contradiction
    cases vs <;> try contradiction
    rename_i str
    rcases zs with _|⟨y,_|zs⟩ <;> simp [LIST_REL] at hr
    cases hr
    dsimp only [flatSem.do_app] at h
    cases h
    refine ⟨.Rval [.Number _],t1,?_,hs,And.intro v_rel.lit_int trivial⟩
    apply eval_op he (by simp) (by simp)
    cases str; simp [hw,closSem.do_app,mlstring.strlen,mlstring.explode_implode,MAP,LENGTH,int_of_num]
  · rcases vs with _|⟨x,vs⟩ <;> try contradiction
    cases x <;> try contradiction
    rename_i x
    cases x <;> try contradiction
    rcases vs with _|⟨y,vs⟩ <;> try contradiction
    cases y <;> try contradiction
    rename_i y
    cases y <;> try contradiction
    cases vs <;> try contradiction
    rename_i str i
    rcases zs with _|⟨z,_|⟨w,_|zs⟩⟩ <;> simp [LIST_REL] at hr
    obtain ⟨hz,hw'⟩ := hr
    cases hz; cases hw'
    have hws := congrArg List.reverse hw
    simp [REVERSE] at hws
    subst ws
    have len : LENGTH (MAP (n2w ∘ ORD) (explode str) : List word8) = mlstring.strlen str := by
      cases str; simp [MAP,LENGTH,mlstring.explode_implode,mlstring.strlen]
    have hc : closSem.do_app (.MemOp (.BoundsCheckByte False))
        [.ByteVector (MAP (n2w ∘ ORD) (explode str)),.Number i] t1 =
        .Rval (closSem.Boolv (0 ≤ i ∧ i < (mlstring.strlen str : Int)),t1) := by
      simp only [closSem.do_app,if_false,len]
    rw [checked_two he (by simp) (by simp) hc]
    dsimp only [flatSem.do_app] at h
    split at h
    · cases h
      rw [if_neg (by omega)]
      exact ⟨_,_,rfl,hs,v_rel.conv_some rfl (by simp)⟩
    rename_i hn
    have hi := num_cast (i := i) (by omega)
    simp only [I,ABS,if_neg hn] at h
    split at h
    · cases h
      rw [if_neg (by omega)]
      exact ⟨_,_,rfl,hs,v_rel.conv_some rfl (by simp)⟩
    cases h
    have ok : 0 ≤ i ∧ i < (mlstring.strlen str : Int) := by omega
    rw [if_pos ok]
    refine ⟨.Rval [.Number _],t1,?_,hs,And.intro v_rel.lit_char trivial⟩
    apply eval_op he (by simp) (by simp)
    have el (cs : string) (n : Nat) (hn : n < LENGTH cs) :
        w2n (EL n (MAP (n2w ∘ ORD) cs) : word8) = ORD (EL n cs) := by
      induction cs generalizing n with
      | nil => simp at hn
      | cons c cs ih =>
        cases n with
        | zero => exact inv c
        | succ n => exact ih n (by simpa using hn)
    have hn' : Num i < mlstring.strlen str := by omega
    simp only [REVERSE,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,
      closSem.do_app,len,if_pos ok]
    cases str with
    | implode cs =>
      rw [mlstring.explode_implode,el _ _ hn']; rfl
  · rcases vs with _|⟨x,_|vs⟩ <;> try contradiction
    rcases zs with _|⟨y,_|zs⟩ <;> simp [LIST_REL] at hr
    dsimp only [flatSem.do_app] at h
    split at h <;> try contradiction
    rename_i as ha
    split at h <;> try contradiction
    rename_i str hs'
    cases h
    obtain ⟨bs,hb,rel⟩ := v_rel_to_list _ _ _ ⟨hr,ha⟩
    have cat (as : List flatSem.v) (bs : List closSem.v) (s : mlstring)
        (hr : LIST_REL v_rel as bs) (hc : flatSem.vs_to_string as = some s) :
        ∃ wss : List (List word8), bs = MAP closSem.v.ByteVector wss ∧
          FLAT wss = MAP (n2w ∘ ORD) (explode s) := by
      induction as generalizing bs s with
      | nil =>
        cases bs <;> simp [LIST_REL] at hr
        simp [flatSem.vs_to_string] at hc
        subst s
        exact ⟨[],rfl,rfl⟩
      | cons a as ih =>
        cases bs <;> simp [LIST_REL] at hr
        cases a <;> try contradiction
        rename_i a
        cases a <;> try contradiction
        rename_i s1
        obtain ⟨hx,hr⟩ := hr
        cases hx
        simp only [flatSem.vs_to_string] at hc
        split at hc <;> try contradiction
        rename_i s2 h2
        cases hc
        obtain ⟨wss,rfl,eq⟩ := ih _ _ hr h2
        refine ⟨MAP (n2w ∘ ORD) (explode s1) :: wss,rfl,?_⟩
        rw [FLAT,eq]
        cases s1; cases s2
        simp [Aux.PD_strcat_implode,mlstring.explode_implode,MAP]
    obtain ⟨wss,rfl,eq⟩ := cat _ _ _ rel hs'
    refine ⟨.Rval [_],t1,?_,hs,And.intro v_rel.lit_str trivial⟩
    apply eval_op he (by simp) (by simp)
    simp only [hw,closSem.do_app]
    rw [choose _ wss hb]
    · simp [eq]
    intro bs hbs
    exact inj closSem.v.ByteVector (by intro x y h; simpa using h) (Option.some.inj (hbs.symm.trans hb))

theorem early_op_str_unsafe {κ φ : Type} {op : flatLang.op} {s1 s2 : flatSem.state κ φ}
    {vs : List flatSem.v} {res2 : semanticPrimitives.result flatSem.v flatSem.v}
    {t t1 : closSem.state κ φ} {xs : List closLang.exp} {db ws : List closSem.v}
    {tt : backend_common.tra} :
    op = .Src .Strsub_unsafe →
    flatSem.do_app s1 op vs = some (s2, res2) ∧ state_rel s1 t1 ∧
      closSem.evaluate (xs, db, t) = (.Rval ws, t1) ∧ LIST_REL v_rel vs (REVERSE ws) ∧
      LENGTH xs = LENGTH vs ∧ op ≠ .Src .Opapp ∧ op ≠ .Src (.ThunkOp .ForceThunk) →
    ∃ res2' t1, closSem.evaluate ([compile_op tt op xs], db, t) = (res2', t1) ∧ state_rel s2 t1 ∧
      semanticPrimitivesProps.result_rel (LIST_REL v_rel) v_rel (evaluate.list_result res2) res2' := by
  rintro rfl ⟨h,hs,he,hr,hl,_⟩
  rcases vs with _|⟨x,vs⟩ <;> try contradiction
  cases x <;> try contradiction
  rename_i x
  cases x <;> try contradiction
  rcases vs with _|⟨y,vs⟩ <;> try contradiction
  cases y <;> try contradiction
  rename_i y
  cases y <;> try contradiction
  cases vs <;> try contradiction
  rename_i str i
  dsimp only [flatSem.do_app] at h
  split at h <;> try contradiction
  rename_i hi
  cases h
  generalize hw : REVERSE ws = zs at hr
  rcases zs with _|⟨z,_|⟨w,_|zs⟩⟩ <;> simp [LIST_REL] at hr
  obtain ⟨hz,hw'⟩ := hr
  cases hz; cases hw'
  refine ⟨.Rval [.Number _],t1,?_,hs,And.intro v_rel.lit_char trivial⟩
  simp only [compile_op]
  apply eval_op he (by simp) (by simp)
  have hi' : (Num i : Int) = i := by
    have hex : ∃ n : Nat, if 0 ≤ i then i = (n : Int) else i = -(n : Int) :=
      ⟨i.toNat,by simp [hi.1]; omega⟩
    have h' := Classical.epsilon_spec hex
    change (if 0 ≤ i then i = (Num i : Int) else i = -(Num i : Int)) at h'
    rw [if_pos hi.1] at h'; exact h'.symm
  have hchar (cs : string) (n : Nat) (hn : n < LENGTH cs) :
      w2n (EL n (MAP (n2w ∘ ORD) cs) : word8) = ORD (EL n cs) := by
    induction cs generalizing n with
    | nil => simp at hn
    | cons c cs ih =>
      cases n with
      | zero =>
        change (BitVec.ofNat (dimindex (Fin 8)) (ORD c)).toNat = ORD c
        rw [BitVec.toNat_ofNat,Aux.dimindex_8,Nat.mod_eq_of_lt (show ORD c < 2 ^ 8 from c.val.isLt)]
      | succ n => exact ih n (by simpa using hn)
  cases str with
  | implode cs =>
    have hn : Num i < LENGTH cs := hi.2
    have hb : 0 ≤ i ∧ i < (LENGTH (MAP (n2w ∘ ORD) cs : List word8) : Int) := by
      simp [MAP,LENGTH] at hn ⊢
      omega
    simp only [hw,closSem.do_app,mlstring.explode_implode,if_pos hb,hchar _ _ hn,mlstring.strsub]
    rfl

theorem early_op_globals {κ φ : Type} {op : flatLang.op} {s1 s2 : flatSem.state κ φ}
    {vs : List flatSem.v} {res2 : semanticPrimitives.result flatSem.v flatSem.v}
    {t t1 : closSem.state κ φ} {xs : List closLang.exp} {db ws : List closSem.v}
    {tt : backend_common.tra} :
    (∃ n, op = .GlobalVarLookup n) ∨ (∃ n, op = .GlobalVarInit n) ∨
      (∃ n, op = .GlobalVarAlloc n) →
    flatSem.do_app s1 op vs = some (s2, res2) ∧ state_rel s1 t1 ∧
      closSem.evaluate (xs, db, t) = (.Rval ws, t1) ∧ LIST_REL v_rel vs (REVERSE ws) ∧
      LENGTH xs = LENGTH vs ∧ op ≠ .Src .Opapp ∧ op ≠ .Src (.ThunkOp .ForceThunk) →
    ∃ res2' t1, closSem.evaluate ([compile_op tt op xs], db, t) = (res2', t1) ∧ state_rel s2 t1 ∧
      semanticPrimitivesProps.result_rel (LIST_REL v_rel) v_rel (evaluate.list_result res2) res2' := by
  rintro hop ⟨h,hs,he,hr,hl,hne⟩
  clear hne
  obtain ⟨ma,ff,cl,st,gl,gg,ic,ptr⟩ := hs
  obtain ⟨g,gs,hg⟩ : ∃ g gs, t1.globals = g :: gs := by
    cases eq : t1.globals with
    | nil => simp [eq] at gl
    | cons => exact ⟨_,_,rfl⟩
  rw [hg] at gg
  change LIST_REL (OPTREL v_rel) s1.globals gs at gg
  obtain ⟨len,rel⟩ := (LIST_REL_EL ..).mp gg
  have get (i : Nat) (hi : i < LENGTH gs) :
      closSem.get_global (i+1) t1.globals = some (EL i gs) := by
    rw [hg,closSem.get_global,if_pos (by simpa using hi)]
    rfl
  generalize hw : REVERSE ws = zs at hr
  rcases hop with ⟨n,rfl⟩|⟨n,rfl⟩|⟨n,rfl⟩
  · cases vs <;> try contradiction
    cases zs <;> simp [LIST_REL] at hr
    dsimp only [flatSem.do_app] at h
    split at h <;> try contradiction
    rename_i hi
    cases h
    obtain ⟨hn,hv⟩ := hi
    rw [len] at hn
    have rv := rel n hn
    cases hv' : EL n s1.globals <;> simp [hv',IS_SOME] at hv rv ⊢
    cases hz : EL n gs <;> simp [hz,OPTREL] at rv
    rename_i z
    refine ⟨.Rval [z],t1,?_,⟨ma,ff,cl,st,gl,by rw [hg]; exact gg,ic,ptr⟩,And.intro rv trivial⟩
    simp only [compile_op]
    apply eval_op he (by simp) (by simp)
    simp [hw,closSem.do_app,get n hn,hz]
  · rcases vs with _|⟨x,_|vs⟩ <;> try contradiction
    rcases zs with _|⟨z,_|zs⟩ <;> simp [LIST_REL] at hr
    dsimp only [flatSem.do_app] at h
    split at h <;> try contradiction
    rename_i hi
    cases h
    obtain ⟨hn,hv⟩ := hi
    rw [len] at hn
    have rv := rel n hn
    cases hv' : EL n s1.globals <;> simp [hv',IS_NONE] at hv rv
    cases hz : EL n gs <;> simp [hz,OPTREL] at rv
    refine ⟨.Rval [closSem.Unit],{t1 with globals := LUPDATE (some z) (n+1) t1.globals},?_,
      ⟨ma,ff,cl,st,?_,?_,ic,ptr⟩,And.intro (early_v_rel_Unitv.mpr rfl) trivial⟩
    · simp only [compile_op]
      rw [(closSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.2.2.1]
      simp [he,hw,closSem.do_app,get n hn,hz]
    · simp [hg,LUPDATE]
    · simp only [hg,LUPDATE,TL]
      apply (LIST_REL_EL ..).mpr
      rw [update_len,update_len,len]
      refine ⟨rfl,fun i hi => ?_⟩
      rw [update_get _ _ _ _ (by omega),update_get _ _ _ _ hn]
      split
      · exact hr
      · exact rel i hi
  · cases vs <;> try contradiction
    dsimp only [flatSem.do_app] at h
    cases h
    refine ⟨.Rval [closSem.Unit],{t1 with globals := t1.globals ++ REPLICATE n none},?_,
      ⟨ma,ff,cl,st,?_,?_,ic,ptr⟩,And.intro (early_v_rel_Unitv.mpr rfl) trivial⟩
    · have num : Num (Int.ofNat n) = n := by
        have h' := Classical.epsilon_spec (show ∃ k : Nat, if 0 ≤ (n : Int) then (n : Int) = k else (n : Int) = -(k : Int) from ⟨n,by simp⟩)
        change (if 0 ≤ (n : Int) then (n : Int) = Num n else (n : Int) = -(Num n : Int)) at h'
        simp at h'
        exact Int.ofNat_inj.mp h'.symm
      simp only [compile_op,eval_let he]
      rw [(closSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.2.2.1]
      have hn : ¬ Int.ofNat n < 0 := Int.not_lt.mpr (Int.natCast_nonneg _)
      simp only [eval_const,REVERSE,List.reverse_singleton,closSem.do_app,if_neg hn,num]
      simp
    · simp [hg]
    · simp only [hg,List.cons_append,TL]
      suffices ∀ (as : List (Option flatSem.v)) (bs : List (Option closSem.v)),
          LIST_REL (OPTREL v_rel) as bs →
          LIST_REL (OPTREL v_rel) (as ++ REPLICATE n none) (bs ++ REPLICATE n none) from this _ _ gg
      intro as
      induction as with
      | nil =>
        intro bs hb
        cases bs <;> simp [LIST_REL] at hb ⊢
        clear hl
        induction n <;> simp [REPLICATE,LIST_REL,OPTREL, *]
      | cons x as ih =>
        intro bs hb
        cases bs <;> simp [LIST_REL] at hb ⊢
        exact ⟨hb.1,ih _ hb.2⟩

theorem early_op_vectors {κ φ : Type} {op : flatLang.op} {s1 s2 : flatSem.state κ φ}
    {vs : List flatSem.v} {res2 : semanticPrimitives.result flatSem.v flatSem.v}
    {t t1 : closSem.state κ φ} {xs : List closLang.exp} {db ws : List closSem.v}
    {tt : backend_common.tra} :
    op = .Src .Vlength ∨ op = .Src .Vsub ∨ op = .Src .Vsub_unsafe ∨ op = .Src .VfromList →
    flatSem.do_app s1 op vs = some (s2, res2) ∧ state_rel s1 t1 ∧
      closSem.evaluate (xs, db, t) = (.Rval ws, t1) ∧ LIST_REL v_rel vs (REVERSE ws) ∧
      LENGTH xs = LENGTH vs ∧ op ≠ .Src .Opapp ∧ op ≠ .Src (.ThunkOp .ForceThunk) →
    ∃ res2' t1, closSem.evaluate ([compile_op tt op xs], db, t) = (res2', t1) ∧ state_rel s2 t1 ∧
      semanticPrimitivesProps.result_rel (LIST_REL v_rel) v_rel (evaluate.list_result res2) res2' := by
  rintro (rfl|rfl|rfl|rfl) ⟨h,hs,he,hr,hl,_⟩ <;>
    generalize hw : REVERSE ws = zs at hr <;> simp only [compile_op]
  · rcases vs with _|⟨v,vs⟩ <;> try contradiction
    cases v <;> try contradiction
    cases vs <;> try contradiction
    rcases zs with _|⟨z,_|zs⟩ <;> simp [LIST_REL] at hr
    cases hr
    rename_i len _
    dsimp only [flatSem.do_app] at h
    cases h
    refine ⟨.Rval [.Number _],t1,?_,hs,And.intro v_rel.lit_int trivial⟩
    apply eval_op he (by simp) (by simp)
    rw [hw,len]; rfl
  case inr.inr.inr =>
    rcases vs with _|⟨v,_|vs⟩ <;> try contradiction
    rcases zs with _|⟨z,_|zs⟩ <;> simp [LIST_REL] at hr
    dsimp only [flatSem.do_app] at h
    split at h <;> try contradiction
    rename_i as ha
    cases h
    obtain ⟨bs,hb,hr'⟩ := v_rel_to_list _ _ _ ⟨hr,ha⟩
    obtain ⟨len,rel⟩ := (LIST_REL_EL ..).mp hr'
    refine ⟨.Rval [.Block 0 bs],t1,?_,hs,And.intro (v_rel.vectorv len (by rwa [len])) trivial⟩
    apply eval_op he (by simp) (by simp)
    simp [hw,closSem.do_app,hb]
  all_goals
    rcases vs with _|⟨v,vs⟩ <;> try contradiction
    cases v <;> try contradiction
    rcases vs with _|⟨x,vs⟩ <;> try contradiction
    cases x <;> try contradiction
    rename_i x
    cases x <;> try contradiction
    cases vs <;> try contradiction
    rename_i as i
    rcases zs with _|⟨z,_|⟨w,_|zs⟩⟩ <;> simp [LIST_REL] at hr
    obtain ⟨hz,hw'⟩ := hr
    cases hw'; cases hz
    rename_i bs len rel
    dsimp only [flatSem.do_app] at h
  · have hws := congrArg List.reverse hw
    simp [REVERSE] at hws
    subst ws
    have hc : closSem.do_app (.BlockOp .BoundsCheckBlock) [.Block 0 bs,.Number i] t1 =
        .Rval (closSem.Boolv (0 ≤ i ∧ i < (LENGTH bs : Int)),t1) := rfl
    rw [checked_two he (by simp) (by simp) hc]
    by_cases hi : i < 0
    · rw [if_pos hi] at h
      cases h
      rw [if_neg (by omega)]
      exact ⟨_,_,rfl,hs,v_rel.conv_some rfl (by simp)⟩
    have hn : 0 ≤ i := by omega
    have hi' : (Num i : Int) = i := by
      have hex : ∃ n : Nat, if 0 ≤ i then i = (n : Int) else i = -(n : Int) :=
        ⟨i.toNat,by simp [hn]; omega⟩
      have h' := Classical.epsilon_spec hex
      change (if 0 ≤ i then i = (Num i : Int) else i = -(Num i : Int)) at h'
      rw [if_pos hn] at h'; exact h'.symm
    simp only [I,ABS,if_neg hi] at h
    split at h
    · cases h
      rw [if_neg (by omega)]
      exact ⟨_,_,rfl,hs,v_rel.conv_some rfl (by simp)⟩
    · cases h
      have ht : Num i < LENGTH as := by omega
      rw [if_pos (by omega)]
      refine ⟨.Rval [_],t1,?_,hs,And.intro (rel _ ht) trivial⟩
      apply eval_op he (by simp) (by simp)
      simp [REVERSE,closSem.do_app,← len,hn,ht]
  · split at h <;> try contradiction
    rename_i hi
    cases h
    refine ⟨.Rval [_],t1,?_,hs,And.intro (rel _ hi.2) trivial⟩
    apply eval_op he (by simp) (by simp)
    simp only [hw,closSem.do_app,← len,if_pos hi]

theorem early_op_arrays {κ φ : Type} {op : flatLang.op} {s1 s2 : flatSem.state κ φ}
    {vs : List flatSem.v} {res2 : semanticPrimitives.result flatSem.v flatSem.v}
    {t t1 : closSem.state κ φ} {xs : List closLang.exp} {db ws : List closSem.v}
    {tt : backend_common.tra} :
    op = .Src .Aalloc ∨ op = .Src .AallocFixed ∨ op = .Src .Asub_unsafe ∨ op = .Src .Asub ∨
      op = .Src .Alength ∨ op = .Src .Aupdate_unsafe ∨ op = .Src .Aupdate →
    flatSem.do_app s1 op vs = some (s2, res2) ∧ state_rel s1 t1 ∧
      closSem.evaluate (xs, db, t) = (.Rval ws, t1) ∧ LIST_REL v_rel vs (REVERSE ws) ∧
      LENGTH xs = LENGTH vs ∧ op ≠ .Src .Opapp ∧ op ≠ .Src (.ThunkOp .ForceThunk) →
    ∃ res2' t1, closSem.evaluate ([compile_op tt op xs], db, t) = (res2', t1) ∧ state_rel s2 t1 ∧
      semanticPrimitivesProps.result_rel (LIST_REL v_rel) v_rel (evaluate.list_result res2) res2' := by
  rintro hop ⟨h,hs,he,hr,hl,_⟩
  have least : LEAST (fun ptr => ¬ (ptr ∈ FDOM t1.refs)) = LENGTH s1.refs := early_state_rel_LEAST hs
  have alloc (as : List flatSem.v) (bs : List closSem.v) (rel : LIST_REL v_rel as bs) :
      state_rel {s1 with refs := s1.refs ++ [.Varray as]}
        {t1 with refs := FUPDATE t1.refs (LENGTH s1.refs,.ValueArray bs)} := by
    refine ⟨hs.1,hs.2.1,hs.2.2.1,?_,hs.2.2.2.2⟩
    have last {α : Type} [Nonempty α] (as : List α) (a : α) :
        EL (LENGTH as) (as ++ [a]) = a := by
      induction as with
      | nil => rfl
      | cons x as ih => exact ih
    intro i
    have len : LENGTH (s1.refs ++ [.Varray as]) = LENGTH s1.refs + 1 := by simp
    simp only [len,FLOOKUP,FUPDATE]
    by_cases hi : i = LENGTH s1.refs
    · subst i; simp [last]; exact rel
    · simp only [if_neg hi]
      have old := hs.2.2.2.1 i
      by_cases lt : i < LENGTH s1.refs
      · rw [if_neg (by omega),el_append _ _ _ lt]
        rwa [if_neg (by omega)] at old
      · rw [if_pos (by omega)]
        rwa [if_pos (by omega)] at old
  generalize hw : REVERSE ws = zs at hr
  rcases hop with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [compile_op]
  case inr.inr.inr.inr.inl =>
    rcases vs with _|⟨x,vs⟩ <;> try contradiction
    cases x <;> try contradiction
    cases vs <;> try contradiction
    rcases zs with _|⟨z,_|zs⟩ <;> simp [LIST_REL] at hr
    cases hr
    dsimp only [flatSem.do_app] at h
    split at h <;> try contradiction
    rename_i as ha
    cases h
    obtain ⟨bs,hb,rel⟩ := lookup_array ⟨hs,ha⟩
    have len := ((LIST_REL_EL ..).mp rel).1
    refine ⟨.Rval [.Number _],t1,?_,hs,And.intro v_rel.lit_int trivial⟩
    apply eval_op he (by simp) (by simp)
    simp only [hw,closSem.do_app,hb,len]
  case inr.inl =>
    dsimp only [flatSem.do_app,semanticPrimitives.store_alloc] at h
    cases h
    refine ⟨.Rval [.RefPtr True (LENGTH s1.refs)],_,?_,alloc vs zs hr,And.intro v_rel.loc trivial⟩
    rw [(closSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.2.2.1]
    simp only [he,hw,closSem.do_app,least]
    simp
  · rcases vs with _|⟨v,vs⟩ <;> try contradiction
    cases v <;> try contradiction
    rename_i v
    cases v <;> try contradiction
    rename_i n
    rcases vs with _|⟨x,_|vs⟩ <;> try contradiction
    rcases zs with _|⟨z,_|⟨y,_|zs⟩⟩ <;> simp [LIST_REL] at hr
    obtain ⟨hz,hy⟩ := hr
    cases hz
    have hws := congrArg List.reverse hw
    simp [REVERSE] at hws
    subst ws
    let db' : List closSem.v := [y,.Number n] ++ db
    have test : closSem.evaluate ([closLang.Op tt (.IntOp .Less)
        [.Op tt (.IntOp (.Const 0)) [],.Var tt 1]],db',t1) = (.Rval [closSem.Boolv (n < 0)],t1) := by
      have hv : closSem.evaluate ([closLang.Var tt 1],db',t1) = (.Rval [.Number n],t1) := eval_var (by simp [db'])
      exact eval_int (by simp) (eval_pair eval_const hv) rfl
    rw [eval_let he,eval_if test]
    dsimp only [flatSem.do_app,semanticPrimitives.store_alloc,I,ABS] at h
    split at h
    · rename_i hn
      cases h
      rw [if_pos hn,eval_subscript]
      exact ⟨_,_,rfl,hs,v_rel.conv_some rfl (by simp)⟩
    · rename_i hn
      cases h
      rw [if_neg hn]
      have ok : 0 ≤ n := by omega
      have rep (k : Nat) : LIST_REL v_rel (REPLICATE k x) (REPLICATE k y) := by
        induction k <;> simp [REPLICATE,LIST_REL, *]
      refine ⟨.Rval [.RefPtr True (LENGTH s1.refs)],_,?_,alloc _ _ (rep (Num n)),And.intro v_rel.loc trivial⟩
      have hv : closSem.evaluate ([closLang.Var tt 0,.Var tt 1],db',t1) =
          (.Rval [y,.Number n],t1) :=
        eval_pair (eval_var (by simp [db'])) (eval_var (by simp [db']))
      rw [(closSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.2.2.1,hv]
      simp only [REVERSE,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,
        closSem.do_app,if_pos ok,least]
      simp
  · rcases vs with _|⟨x,vs⟩ <;> try contradiction
    cases x <;> try contradiction
    rename_i b ptr
    rcases vs with _|⟨v,vs⟩ <;> try contradiction
    cases v <;> try contradiction
    rename_i v
    cases v <;> try contradiction
    rename_i i
    cases vs <;> try contradiction
    rcases zs with _|⟨z,_|⟨u,_|zs⟩⟩ <;> simp [LIST_REL] at hr
    obtain ⟨hz,hu⟩ := hr
    cases hz; cases hu
    dsimp only [flatSem.do_app] at h
    split at h <;> try contradiction
    rename_i as ha
    obtain ⟨bs,hb,rel⟩ := lookup_array ⟨hs,ha⟩
    obtain ⟨len,rv⟩ := (LIST_REL_EL ..).mp rel
    have hws := congrArg List.reverse hw
    simp [REVERSE] at hws
    subst ws
    split at h <;> try contradiction
    rename_i hn
    have hi := num_cast (i := i) (by omega)
    simp only [I,ABS,if_neg hn] at h
    split at h <;> try contradiction
    have ok : 0 ≤ i ∧ i < (LENGTH bs : Int) := by omega
    cases h
    refine ⟨.Rval [_],t1,?_,hs,And.intro (rv (Num i) (by omega)) trivial⟩
    apply eval_op he (by simp) (by simp)
    simp only [REVERSE,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,
      closSem.do_app,hb,if_pos ok]
  · rcases vs with _|⟨x,vs⟩ <;> try contradiction
    cases x <;> try contradiction
    rename_i b ptr
    rcases vs with _|⟨v,vs⟩ <;> try contradiction
    cases v <;> try contradiction
    rename_i v
    cases v <;> try contradiction
    rename_i i
    cases vs <;> try contradiction
    rcases zs with _|⟨z,_|⟨u,_|zs⟩⟩ <;> simp [LIST_REL] at hr
    obtain ⟨hz,hu⟩ := hr
    cases hz; cases hu
    dsimp only [flatSem.do_app] at h
    split at h <;> try contradiction
    rename_i as ha
    obtain ⟨bs,hb,rel⟩ := lookup_array ⟨hs,ha⟩
    obtain ⟨len,rv⟩ := (LIST_REL_EL ..).mp rel
    have hws := congrArg List.reverse hw
    simp [REVERSE] at hws
    subst ws
    have hc : closSem.do_app (.MemOp .BoundsCheckArray) [.RefPtr b ptr,.Number i] t1 =
        .Rval (closSem.Boolv (0 ≤ i ∧ i < (LENGTH bs : Int)),t1) := by
      simp [closSem.do_app,hb]
    rw [checked_two he (by simp) (by simp) hc]
    split at h
    · cases h
      rw [if_neg (by omega)]
      exact ⟨_,_,rfl,hs,v_rel.conv_some rfl (by simp)⟩
    rename_i hn
    have hi := num_cast (i := i) (by omega)
    simp only [I,ABS,if_neg hn] at h
    split at h
    · cases h
      rw [if_neg (by omega)]
      exact ⟨_,_,rfl,hs,v_rel.conv_some rfl (by simp)⟩
    have ok : 0 ≤ i ∧ i < (LENGTH bs : Int) := by omega
    rw [if_pos ok]
    cases h
    refine ⟨.Rval [_],t1,?_,hs,And.intro (rv (Num i) (by omega)) trivial⟩
    apply eval_op he (by simp) (by simp)
    simp only [REVERSE,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,
      closSem.do_app,hb,if_pos ok]
  · rcases vs with _|⟨x,vs⟩ <;> try contradiction
    cases x <;> try contradiction
    rename_i b ptr
    rcases vs with _|⟨v,vs⟩ <;> try contradiction
    cases v <;> try contradiction
    rename_i v
    cases v <;> try contradiction
    rename_i i
    rcases vs with _|⟨x,_|vs⟩ <;> try contradiction
    rcases zs with _|⟨z,_|⟨u,_|⟨y,_|zs⟩⟩⟩ <;> simp [LIST_REL] at hr
    obtain ⟨hz,hu,hy⟩ := hr
    cases hz; cases hu
    dsimp only [flatSem.do_app] at h
    split at h <;> try contradiction
    rename_i as ha
    obtain ⟨bs,hb,rel⟩ := lookup_array ⟨hs,ha⟩
    obtain ⟨len,rv⟩ := (LIST_REL_EL ..).mp rel
    have hws := congrArg List.reverse hw
    simp [REVERSE] at hws
    subst ws
    split at h <;> try contradiction
    rename_i hn
    have hi := num_cast (i := i) (by omega)
    simp only [I,ABS,if_neg hn] at h
    split at h <;> try contradiction
    have ok : 0 ≤ i ∧ i < (LENGTH bs : Int) := by omega
    split at h <;> try contradiction
    rename_i rs hu
    cases h
    simp [semanticPrimitives.store_assign] at hu
    obtain ⟨⟨hp,_⟩,rfl⟩ := hu
    have rel' : LIST_REL v_rel (LUPDATE x (Num i) as) (LUPDATE y (Num i) bs) := by
      apply (LIST_REL_EL ..).mpr
      rw [update_len,update_len]
      refine ⟨len,fun j hj => ?_⟩
      rw [update_get _ _ _ _ (by omega),update_get _ _ _ _ (by omega)]
      split
      · exact hy
      · exact rv j hj
    refine ⟨.Rval [closSem.Unit],_,?_,early_state_rel_value_array_update ⟨hs,hp,rel'⟩,And.intro (early_v_rel_Unitv.mpr rfl) trivial⟩
    rw [(closSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.2.2.1]
    simp only [he,REVERSE,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
      closSem.do_app,hb,if_pos ok]
    simp
  · rcases vs with _|⟨x,vs⟩ <;> try contradiction
    cases x <;> try contradiction
    rename_i b ptr
    rcases vs with _|⟨v,vs⟩ <;> try contradiction
    cases v <;> try contradiction
    rename_i v
    cases v <;> try contradiction
    rename_i i
    rcases vs with _|⟨x,_|vs⟩ <;> try contradiction
    rcases zs with _|⟨z,_|⟨u,_|⟨y,_|zs⟩⟩⟩ <;> simp [LIST_REL] at hr
    obtain ⟨hz,hu,hy⟩ := hr
    cases hz; cases hu
    dsimp only [flatSem.do_app] at h
    split at h <;> try contradiction
    rename_i as ha
    obtain ⟨bs,hb,rel⟩ := lookup_array ⟨hs,ha⟩
    obtain ⟨len,rv⟩ := (LIST_REL_EL ..).mp rel
    have hws := congrArg List.reverse hw
    simp [REVERSE] at hws
    subst ws
    have hc : closSem.do_app (.MemOp .BoundsCheckArray) [.RefPtr b ptr,.Number i] t1 =
        .Rval (closSem.Boolv (0 ≤ i ∧ i < (LENGTH bs : Int)),t1) := by
      simp [closSem.do_app,hb]
    rw [checked_three he (by simp) (by simp) hc]
    split at h
    · cases h
      rw [if_neg (by omega)]
      exact ⟨_,_,rfl,hs,v_rel.conv_some rfl (by simp)⟩
    rename_i hn
    have hi := num_cast (i := i) (by omega)
    simp only [I,ABS,if_neg hn] at h
    split at h
    · cases h
      rw [if_neg (by omega)]
      exact ⟨_,_,rfl,hs,v_rel.conv_some rfl (by simp)⟩
    have ok : 0 ≤ i ∧ i < (LENGTH bs : Int) := by omega
    rw [if_pos ok]
    split at h <;> try contradiction
    rename_i rs hu
    cases h
    simp [semanticPrimitives.store_assign] at hu
    obtain ⟨⟨hp,_⟩,rfl⟩ := hu
    have rel' : LIST_REL v_rel (LUPDATE x (Num i) as) (LUPDATE y (Num i) bs) := by
      apply (LIST_REL_EL ..).mpr
      rw [update_len,update_len]
      refine ⟨len,fun j hj => ?_⟩
      rw [update_get _ _ _ _ (by omega),update_get _ _ _ _ (by omega)]
      split
      · exact hy
      · exact rv j hj
    refine ⟨.Rval [closSem.Unit],_,?_,early_state_rel_value_array_update ⟨hs,hp,rel'⟩,And.intro (early_v_rel_Unitv.mpr rfl) trivial⟩
    rw [(closSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.2.2.1]
    simp only [he,REVERSE,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
      closSem.do_app,hb,if_pos ok]
    simp

theorem early_op_blocks {κ φ : Type} {op : flatLang.op} {s1 s2 : flatSem.state κ φ}
    {vs : List flatSem.v} {res2 : semanticPrimitives.result flatSem.v flatSem.v}
    {t t1 : closSem.state κ φ} {xs : List closLang.exp} {db ws : List closSem.v}
    {tt : backend_common.tra} :
    (∃ n0 n1, op = .TagLenEq n0 n1) ∨ (∃ l, op = .LenEq l) ∨ op = .Src .ListAppend →
    flatSem.do_app s1 op vs = some (s2, res2) ∧ state_rel s1 t1 ∧
      closSem.evaluate (xs, db, t) = (.Rval ws, t1) ∧ LIST_REL v_rel vs (REVERSE ws) ∧
      LENGTH xs = LENGTH vs ∧ op ≠ .Src .Opapp ∧ op ≠ .Src (.ThunkOp .ForceThunk) →
    ∃ res2' t1, closSem.evaluate ([compile_op tt op xs], db, t) = (res2', t1) ∧ state_rel s2 t1 ∧
      semanticPrimitivesProps.result_rel (LIST_REL v_rel) v_rel (evaluate.list_result res2) res2' := by
  rintro (⟨n,l,rfl⟩|⟨l,rfl⟩|rfl) ⟨h,hs,he,hr,hl,_⟩ <;>
    generalize hw : REVERSE ws = zs at hr
  · rcases vs with _|⟨x,vs⟩ <;> try contradiction
    cases x <;> try contradiction
    rename_i tag vs'
    rcases tag with _|⟨tag,ty⟩ <;> try contradiction
    cases vs <;> try contradiction
    rcases zs with _|⟨z,_|zs⟩ <;> simp [LIST_REL] at hr
    cases hr
    rename_i ys hy _
    dsimp only [flatSem.do_app] at h
    cases h
    refine ⟨.Rval [closSem.Boolv _],t1,?_,hs,And.intro (early_v_rel_Boolv.mpr rfl) trivial⟩
    simp only [compile_op]
    apply eval_op he (by simp) (by simp)
    rw [hw,hy]; rfl
  · rcases vs with _|⟨x,vs⟩ <;> try contradiction
    cases x <;> try contradiction
    cases vs <;> try contradiction
    rcases zs with _|⟨z,_|zs⟩ <;> simp [LIST_REL] at hr
    dsimp only [flatSem.do_app] at h
    cases h
    refine ⟨.Rval [closSem.Boolv _],t1,?_,hs,And.intro (early_v_rel_Boolv.mpr rfl) trivial⟩
    simp only [compile_op]
    apply eval_op he (by simp) (by simp)
    cases hr <;> rename_i hy _ <;> rw [hw,hy] <;> rfl
  · rcases vs with _|⟨x,_|⟨y,_|vs⟩⟩ <;> try contradiction
    rcases zs with _|⟨z,_|⟨w,_|zs⟩⟩ <;> simp [LIST_REL] at hr
    dsimp only [flatSem.do_app] at h
    split at h <;> try contradiction
    rename_i as bs ha hb
    cases h
    obtain ⟨us,hu,hau⟩ := v_rel_to_list _ _ _ ⟨hr.1,ha⟩
    obtain ⟨vs,hv,hbv⟩ := v_rel_to_list _ _ _ ⟨hr.2,hb⟩
    have rel : LIST_REL v_rel (as ++ bs) (us ++ vs) := by
      clear ha hu
      induction as generalizing us with
      | nil => cases us <;> simp_all only [LIST_REL,List.nil_append]
      | cons x as ih =>
        cases us <;> simp [LIST_REL] at hau ⊢
        exact ⟨hau.1, ih _ hau.2⟩
    refine ⟨.Rval [closSem.list_to_v (us ++ vs)],t1,?_,hs,And.intro (IMP_v_rel_to_list _ _ rel) trivial⟩
    simp only [compile_op]
    apply eval_op he (by simp) (by simp)
    simp [hw,closSem.do_app,hu,hv]

theorem early_MAP_n2w_ORD_eq :
    ∀ s s' : string,
      (MAP (n2w ∘ ORD) s : List word8) = MAP (n2w ∘ ORD) s' ↔ s = s' := by
  intro s t
  constructor
  · intro h
    have f := congrArg bytes_to_mlstring h
    have inv (l : string) : bytes_to_mlstring (MAP (n2w ∘ ORD) l) = mlstring.implode l := by
      simpa only [mlstring.explode_implode] using bytes_to_mlstring_explode (mlstring.implode l)
    rw [inv,inv] at f
    simpa only [mlstring.explode_implode] using congrArg explode f
  · exact fun h => h ▸ rfl

theorem early_imp_cmp_eq_num_cmp {m n : Nat} :
    ∀ cmp : ast.opb,
      semanticPrimitives.int_cmp cmp (Int.ofNat m) (Int.ofNat n) ↔
        semanticPrimitives.num_cmp cmp m n := by
  intro cmp
  cases cmp <;> simp [semanticPrimitives.int_cmp, semanticPrimitives.num_cmp]

theorem early_check_type_IntT_flat_to_v {v : flatSem.v} :
    semanticPrimitives.check_type .IntT (flatSem.flat_to_v v) → ∃ i, v = .Litv (.IntLit i) := by
 
  cases v <;> simp [flatSem.flat_to_v,semanticPrimitives.check_type,semanticPrimitives.Boolv]
  repeat' split
  all_goals simp_all

theorem early_check_type_Float64T_flat_to_v {v : flatSem.v} :
    semanticPrimitives.check_type .Float64T (flatSem.flat_to_v v) →
    ∃ w, v = .Litv (.Float64 w) := by
  cases v <;> simp [flatSem.flat_to_v,semanticPrimitives.check_type,semanticPrimitives.Boolv]
  repeat' split
  all_goals simp_all

theorem early_check_type_WordT_W8_flat_to_v {v : flatSem.v} :
    semanticPrimitives.check_type (.WordT .W8) (flatSem.flat_to_v v) →
    ∃ w, v = .Litv (.Word8 w) := by
  cases v <;> simp [flatSem.flat_to_v,semanticPrimitives.check_type,semanticPrimitives.Boolv]
  repeat' split
  all_goals simp_all

theorem early_check_type_WordT_W64_flat_to_v {v : flatSem.v} :
    semanticPrimitives.check_type (.WordT .W64) (flatSem.flat_to_v v) →
    ∃ w, v = .Litv (.Word64 w) := by
  cases v <;> simp [flatSem.flat_to_v,semanticPrimitives.check_type,semanticPrimitives.Boolv]
  repeat' split
  all_goals simp_all

theorem early_check_type_CharT_flat_to_v {v : flatSem.v} :
    semanticPrimitives.check_type .CharT (flatSem.flat_to_v v) → ∃ c, v = .Litv (.Char c) := by
 
  cases v <;> simp [flatSem.flat_to_v,semanticPrimitives.check_type,semanticPrimitives.Boolv]
  repeat' split
  all_goals simp_all

theorem early_check_type_BoolT_flat_to_v {v : flatSem.v} :
    semanticPrimitives.check_type .BoolT (flatSem.flat_to_v v) →
    v = flatSem.Boolv False ∨ v = flatSem.Boolv True := by
  cases v <;> simp [flatSem.flat_to_v,semanticPrimitives.check_type,semanticPrimitives.Boolv]
  repeat' split
  all_goals simp_all

theorem early_op_arith {κ φ : Type} {op : flatLang.op} {s1 s2 : flatSem.state κ φ}
    {vs : List flatSem.v} {res2 : semanticPrimitives.result flatSem.v flatSem.v}
    {t t1 : closSem.state κ φ} {xs : List closLang.exp} {db ws : List closSem.v}
    {tt : backend_common.tra} :
    (∃ a ty, op = .Src (.Arith a ty)) →
    flatSem.do_app s1 op vs = some (s2, res2) ∧ state_rel s1 t1 ∧
      closSem.evaluate (xs, db, t) = (.Rval ws, t1) ∧ LIST_REL v_rel vs (REVERSE ws) ∧
      LENGTH xs = LENGTH vs ∧ op ≠ .Src .Opapp ∧ op ≠ .Src (.ThunkOp .ForceThunk) →
    ∃ res2' t1, closSem.evaluate ([compile_op tt op xs], db, t) = (res2', t1) ∧ state_rel s2 t1 ∧
      semanticPrimitivesProps.result_rel (LIST_REL v_rel) v_rel (evaluate.list_result res2) res2' := by
  rintro ⟨a,ty,rfl⟩ ⟨h,hs,he,hr,hl,hne⟩
  dsimp only [flatSem.do_app] at h
  split at h <;> try contradiction
  rename_i ht
  generalize hw : REVERSE ws = zs at hr
  simp only [compile_op]
  rcases ty with _|_|_|_|(_|_)|_ <;> try contradiction
  case BoolT =>
    cases a <;> try contradiction
    rcases vs with _|⟨x,_|vs⟩ <;> try contradiction
    rcases zs with _|⟨z,_|zs⟩ <;> simp [LIST_REL] at hr
    obtain h1|h1 := early_check_type_BoolT_flat_to_v ht.1 <;> subst x <;> rw [early_v_rel_Boolv] at hr <;> subst z
    all_goals
      simp [semanticPrimitives.do_arith,MAP,flatSem.flat_to_v,flatSem.v_to_flat,semanticPrimitives.the_Boolv,
        semanticPrimitives.Boolv,flatSem.Boolv,true_tag,false_tag,mlstring.mlit,HOL.lit] at h
      obtain ⟨rfl,rfl⟩ := h
      simp only [compile_arith]
    · refine ⟨.Rval [closSem.Boolv True],t1,?_,hs,And.intro (by simpa [flatSem.Boolv,true_tag,false_tag] using (early_v_rel_Boolv (b := True) (v := closSem.Boolv True)).mpr rfl) trivial⟩
      apply eval_op he (by simp) (by simp)
      simp [hw,closSem.do_app,closSem.Boolv,true_tag,false_tag]
    · refine ⟨.Rval [closSem.Boolv False],t1,?_,hs,And.intro (by simpa [flatSem.Boolv,true_tag,false_tag] using (early_v_rel_Boolv (b := False) (v := closSem.Boolv False)).mpr rfl) trivial⟩
      apply eval_op he (by simp) (by simp)
      simp [hw,closSem.do_app,closSem.Boolv,true_tag,false_tag]
  case Float64T =>
    rcases vs with _|⟨x,_|⟨y,_|⟨z,_|vs⟩⟩⟩ <;> try solve | cases a <;> contradiction
    · obtain ⟨i,rfl⟩ := early_check_type_Float64T_flat_to_v ht.1
      rcases zs with _|⟨u,_|zs⟩ <;> simp [LIST_REL] at hr
      cases hr
      cases a <;> try contradiction
      all_goals
        dsimp only [semanticPrimitives.do_arith,MAP,List.map_cons,List.map_nil,flatSem.flat_to_v,flatSem.v_to_flat] at h
        cases h
        refine ⟨.Rval [_],t1,?_,hs,And.intro v_rel.lit_float64 trivial⟩
        simp only [compile_arith]
        apply eval_op he (by simp) (by simp)
        rw [hw]; rfl
    · obtain ⟨i,rfl⟩ := early_check_type_Float64T_flat_to_v ht.1
      obtain ⟨j,rfl⟩ := early_check_type_Float64T_flat_to_v ht.2.1
      rcases zs with _|⟨u,_|⟨v,_|zs⟩⟩ <;> simp [LIST_REL] at hr
      obtain ⟨hu,hv⟩ := hr
      cases hu; cases hv
      cases a <;> try contradiction
      all_goals
        dsimp only [semanticPrimitives.do_arith,MAP,List.map_cons,List.map_nil,flatSem.flat_to_v,flatSem.v_to_flat] at h
        cases h
        refine ⟨.Rval [_],t1,?_,hs,And.intro v_rel.lit_float64 trivial⟩
        simp only [compile_arith]
        apply eval_op he (by simp) (by simp)
        rw [hw]; rfl
    · obtain ⟨i,rfl⟩ := early_check_type_Float64T_flat_to_v ht.1
      obtain ⟨j,rfl⟩ := early_check_type_Float64T_flat_to_v ht.2.1
      obtain ⟨k,rfl⟩ := early_check_type_Float64T_flat_to_v ht.2.2.1
      rcases zs with _|⟨u,_|⟨v,_|⟨w,_|zs⟩⟩⟩ <;> simp [LIST_REL] at hr
      obtain ⟨hu,hv,hw'⟩ := hr
      cases hu; cases hv; cases hw'
      cases a <;> try contradiction
      dsimp only [semanticPrimitives.do_arith,MAP,List.map_cons,List.map_nil,flatSem.flat_to_v,flatSem.v_to_flat] at h
      cases h
      refine ⟨.Rval [_],t1,?_,hs,And.intro v_rel.lit_float64 trivial⟩
      simp only [compile_arith]
      apply eval_op he (by simp) (by simp)
      rw [hw]; rfl
  all_goals
    rcases vs with _|⟨x,_|⟨y,_|vs⟩⟩ <;> try solve | cases a <;> first | contradiction | rename_i mode; cases mode <;> contradiction
    rcases zs with _|⟨u,_|⟨v,_|zs⟩⟩ <;> simp [LIST_REL] at hr
    obtain ⟨hu,hv⟩ := hr
    first
      | obtain ⟨i,rfl⟩ := early_check_type_IntT_flat_to_v ht.1
        obtain ⟨j,rfl⟩ := early_check_type_IntT_flat_to_v ht.2.1
      | obtain ⟨i,rfl⟩ := early_check_type_WordT_W8_flat_to_v ht.1
        obtain ⟨j,rfl⟩ := early_check_type_WordT_W8_flat_to_v ht.2.1
      | obtain ⟨i,rfl⟩ := early_check_type_WordT_W64_flat_to_v ht.1
        obtain ⟨j,rfl⟩ := early_check_type_WordT_W64_flat_to_v ht.2.1
    cases hu; cases hv
  · have hws := congrArg List.reverse hw
    simp [REVERSE] at hws
    subst ws
    have v0 : closSem.evaluate ([closLang.Var tt 0],[.Number j,.Number i] ++ db,t1) = (.Rval [.Number j],t1) :=
      eval_var (by simp)
    have v1 : closSem.evaluate ([closLang.Var tt 1],[.Number j,.Number i] ++ db,t1) = (.Rval [.Number i],t1) :=
      eval_var (by simp)
    cases a <;> try contradiction
    all_goals try (rename_i mode; guard_hyp mode : ast.div_round; cases mode)
    all_goals
      dsimp only [semanticPrimitives.do_arith,MAP,List.map_cons,List.map_nil,flatSem.flat_to_v,flatSem.v_to_flat,
        semanticPrimitives.the_Litv_IntLit] at h
      simp only [compile_arith]
    all_goals try solve
      | cases h
        refine ⟨.Rval [_],t1,?_,hs,And.intro v_rel.lit_int trivial⟩
        apply eval_op he (by simp) (by simp)
        rfl
    all_goals
      first
        | rw [eval_let he,eval_if (eval_eq_zero v0),eval_div_raise]
        | rw [early_evaluate_compile_trunc_div (k := 0) (x := i) (y := j) ⟨he,by simp,rfl,rfl,rfl⟩]
      by_cases hj : j = 0
      · rw [if_pos hj] at h ⊢
        cases h
        exact ⟨_,_,rfl,hs,v_rel.conv_some rfl (by simp)⟩
      · rw [if_neg hj] at h ⊢
        cases h
        refine ⟨.Rval [_],t1,?_,hs,And.intro v_rel.lit_int trivial⟩
        first
          | simp only [if_true,if_false]
          | apply eval_int (by simp) (eval_pair v0 v1)
            simp [closSem.do_int_app,REVERSE,hj]
  · have choice : option_some (fun p : word8 × word8 =>
        Int.ofNat (w2n i) = (w2n p.1 : Int) ∧ Int.ofNat (w2n j) = (w2n p.2 : Int)) = some (i,j) := by
      let P := fun p : word8 × word8 =>
        Int.ofNat (w2n i) = (w2n p.1 : Int) ∧ Int.ofNat (w2n j) = (w2n p.2 : Int)
      have ex : ∃ p, P p := ⟨(i,j),rfl,rfl⟩
      change option_some P = _
      rw [option_some,dif_pos ex]
      have hp := Classical.epsilon_spec ex
      congr 1
      exact Prod.ext (BitVec.eq_of_toNat_eq (Int.ofNat_inj.mp hp.1).symm)
        (BitVec.eq_of_toNat_eq (Int.ofNat_inj.mp hp.2).symm)
    cases a <;> try contradiction
    all_goals
      dsimp only [semanticPrimitives.do_arith,MAP,List.map_cons,List.map_nil,flatSem.flat_to_v,flatSem.v_to_flat,
        semanticPrimitives.the_Litv_Word8] at h
      cases h
      refine ⟨.Rval [_],t1,?_,hs,And.intro v_rel.lit_word8 trivial⟩
      simp only [compile_arith]
      try rw [evaluate_compile_shift]
      apply eval_op he (by simp) (by simp)
      simp only [hw,closSem.do_app,closSem.do_word_app,choice]
      first | rfl | rename_i sh; cases sh <;> rfl
  · cases a <;> try contradiction
    all_goals
      dsimp only [semanticPrimitives.do_arith,MAP,List.map_cons,List.map_nil,flatSem.flat_to_v,flatSem.v_to_flat,
        semanticPrimitives.the_Litv_Word64] at h
      cases h
      refine ⟨.Rval [_],t1,?_,hs,And.intro v_rel.lit_word64 trivial⟩
      simp only [compile_arith]
      try rw [evaluate_compile_shift]
      apply eval_op he (by simp) (by simp)
      rw [hw]
      first | rfl | rename_i sh; cases sh <;> rfl

theorem early_op_from_to {κ φ : Type} {op : flatLang.op} {s1 s2 : flatSem.state κ φ}
    {vs : List flatSem.v} {res2 : semanticPrimitives.result flatSem.v flatSem.v}
    {t t1 : closSem.state κ φ} {xs : List closLang.exp} {db ws : List closSem.v}
    {tt : backend_common.tra} :
    (∃ ty1 ty2, op = .Src (.FromTo ty1 ty2)) →
    flatSem.do_app s1 op vs = some (s2, res2) ∧ state_rel s1 t1 ∧
      closSem.evaluate (xs, db, t) = (.Rval ws, t1) ∧ LIST_REL v_rel vs (REVERSE ws) ∧
      LENGTH xs = LENGTH vs ∧ op ≠ .Src .Opapp ∧ op ≠ .Src (.ThunkOp .ForceThunk) →
    ∃ res2' t1, closSem.evaluate ([compile_op tt op xs], db, t) = (res2', t1) ∧ state_rel s2 t1 ∧
      semanticPrimitivesProps.result_rel (LIST_REL v_rel) v_rel (evaluate.list_result res2) res2' := by
  rintro ⟨a,b,rfl⟩ ⟨h,hs,he,hr,hl,hne⟩
  rcases vs with _|⟨x,_|vs⟩ <;> try contradiction
  generalize hw : REVERSE ws = zs at hr
  rcases zs with _|⟨z,_|zs⟩ <;> simp [LIST_REL] at hr
  have hws := congrArg List.reverse hw
  simp [REVERSE] at hws
  subst ws
  obtain ⟨e,rfl⟩ := List.length_eq_one_iff.mp hl
  dsimp only [flatSem.do_app] at h
  split at h <;> try contradiction
  rename_i ht
  rcases a with _|_|_|_|(_|_)|_ <;> rcases b with _|_|_|_|(_|_)|_ <;> try contradiction
  all_goals
    first
      | obtain ⟨i,rfl⟩ := early_check_type_IntT_flat_to_v ht
      | obtain ⟨c,rfl⟩ := early_check_type_CharT_flat_to_v ht
      | obtain ⟨w,rfl⟩ := early_check_type_WordT_W8_flat_to_v ht
      | obtain ⟨w,rfl⟩ := early_check_type_WordT_W64_flat_to_v ht
      | obtain ⟨w,rfl⟩ := early_check_type_Float64T_flat_to_v ht
    cases hr
    dsimp only [semanticPrimitives.do_conversion,flatSem.flat_to_v,flatSem.v_to_flat,
      semanticPrimitives.the_Litv_IntLit,semanticPrimitives.the_Litv_Char,semanticPrimitives.the_Litv_Float64,
      semanticPrimitives.the_Litv_Word8,semanticPrimitives.the_Litv_Word64] at h
    simp only [compile_op,arg1]
  · let db' := [closSem.Number i] ++ db
    have hv : closSem.evaluate ([closLang.Var tt 0],db',t1) = (.Rval [.Number i],t1) := eval_var (by simp [db'])
    have neg : closSem.evaluate ([closLang.Op tt (.IntOp .Less)
        [.Op .None (.IntOp (.Const 0)) [],.Var tt 0]],db',t1) = (.Rval [closSem.Boolv (i < 0)],t1) :=
      eval_int (by simp) (eval_pair eval_const hv) rfl
    have big : closSem.evaluate ([closLang.Op tt (.IntOp .Less)
        [.Var tt 0,.Op .None (.IntOp (.Const 255)) []]],db',t1) = (.Rval [closSem.Boolv (255 < i)],t1) :=
      eval_int (by simp) (eval_pair hv eval_const) rfl
    rw [eval_let he,eval_if neg,eval_if big,eval_chr_exn,hv]
    by_cases bad : i < 0 ∨ i > 255
    · rw [if_pos bad] at h
      cases h
      have eq : i < 0 ∨ 255 < i := bad
      rcases eq with hn|hb
      · rw [if_pos hn]; exact ⟨_,_,rfl,hs,v_rel.conv_some rfl (by simp)⟩
      · rw [if_neg (by omega),if_pos hb]; exact ⟨_,_,rfl,hs,v_rel.conv_some rfl (by simp)⟩
    · rw [if_neg bad] at h
      cases h
      rw [if_neg (by omega),if_neg (by omega)]
      refine ⟨_,_,rfl,hs,And.intro ?_ trivial⟩
      have hn : 0 ≤ i := by omega
      have hi := num_cast hn
      have eq : Int.ofNat (ORD (CHR (Num (ABS i)))) = i := by
        rw [ABS,if_neg (by omega),Aux.ORD_CHR _ (by omega)]
        exact hi
      simpa only [eq] using (v_rel.lit_char (c := CHR (Num (ABS i))))
  · cases h
    let db' := [closSem.Number i] ++ db
    have hv : closSem.evaluate ([closLang.Var tt 0],db',t1) = (.Rval [.Number i],t1) := eval_var (by simp [db'])
    have neg : closSem.evaluate ([closLang.Op tt (.IntOp .Less)
        [.Op .None (.IntOp (.Const 0)) [],.Var tt 0]],db',t1) = (.Rval [closSem.Boolv (i < 0)],t1) :=
      eval_int (by simp) (eval_pair eval_const hv) rfl
    have small : closSem.evaluate ([closLang.Op tt (.IntOp .Less)
        [.Op .None (.IntOp (.Const 256)) [],.Var tt 0]],db',t1) = (.Rval [closSem.Boolv (i < 256)],t1) :=
      eval_int (by simp) (eval_pair eval_const hv) rfl
    have md : closSem.evaluate ([closLang.Op tt (.IntOp .Mod)
        [.Op .None (.IntOp (.Const 256)) [],.Var tt 0]],db',t1) = (.Rval [.Number (int_mod i 256)],t1) :=
      eval_int (by simp) (eval_pair eval_const hv) (by simp [closSem.do_int_app,REVERSE])
    rw [eval_let he,eval_if neg,eval_if small,md,hv]
    refine ⟨.Rval [.Number (int_mod i 256)],t1,?_,hs,And.intro ?_ trivial⟩
    · split <;> try rfl
      split <;> try rfl
      rw [int_mod,if_neg (by decide),Int.fmod_eq_emod_of_nonneg _ (by decide),Int.emod_eq_of_lt (by omega) (by omega)]
    · rw [← word_mod]; exact v_rel.lit_word8
  · cases h
    refine ⟨.Rval [_],t1,?_,hs,And.intro v_rel.lit_word64 trivial⟩
    apply eval_op he (by simp) (by simp)
    rfl
  · cases h
    rw [eval_let he,eval_var (by simp)]
    exact ⟨_,_,rfl,hs,And.intro v_rel.lit_int trivial⟩
  · cases h
    rw [eval_let he,eval_var (by simp)]
    have eq : w2n (mlstring.char_to_word8 c) = ORD c := by
      change (BitVec.ofNat (dimindex (Fin 8)) (ORD c)).toNat = ORD c
      rw [BitVec.toNat_ofNat,Aux.dimindex_8,Nat.mod_eq_of_lt (show ORD c < 2 ^ 8 from c.val.isLt)]
    refine ⟨_,_,rfl,hs,And.intro ?_ trivial⟩
    simpa only [eq] using (v_rel.lit_word8 (b := mlstring.char_to_word8 c))
  · cases h
    exact ⟨_,_,he,hs,And.intro v_rel.lit_int trivial⟩
  · cases h
    rw [eval_let he,eval_var (by simp)]
    refine ⟨_,_,rfl,hs,And.intro ?_ trivial⟩
    have eq : ORD (mlstring.word8_to_char w) = w2n w := Aux.ORD_CHR _ (w2n_lt_256 w)
    simpa only [eq] using (v_rel.lit_char (c := mlstring.word8_to_char w))
  · cases h
    refine ⟨.Rval [_],t1,?_,hs,And.intro v_rel.lit_int trivial⟩
    apply eval_op he (by simp) (by simp)
    rfl
  · cases h
    rw [eval_let he,eval_var (by simp)]
    exact ⟨_,_,rfl,hs,And.intro v_rel.lit_float64 trivial⟩
  · cases h
    rw [eval_let he,eval_var (by simp)]
    exact ⟨_,_,rfl,hs,And.intro v_rel.lit_word64 trivial⟩

theorem early_op_test {κ φ : Type} {op : flatLang.op} {s1 s2 : flatSem.state κ φ}
    {vs : List flatSem.v} {res2 : semanticPrimitives.result flatSem.v flatSem.v}
    {t t1 : closSem.state κ φ} {xs : List closLang.exp} {db ws : List closSem.v}
    {tt : backend_common.tra} :
    (∃ test ty, op = .Src (.Test test ty)) →
    flatSem.do_app s1 op vs = some (s2, res2) ∧ state_rel s1 t1 ∧
      closSem.evaluate (xs, db, t) = (.Rval ws, t1) ∧ LIST_REL v_rel vs (REVERSE ws) ∧
      LENGTH xs = LENGTH vs ∧ op ≠ .Src .Opapp ∧ op ≠ .Src (.ThunkOp .ForceThunk) →
    ∃ res2' t1, closSem.evaluate ([compile_op tt op xs], db, t) = (res2', t1) ∧ state_rel s2 t1 ∧
      semanticPrimitivesProps.result_rel (LIST_REL v_rel) v_rel (evaluate.list_result res2) res2' := by
  rintro ⟨test,ty,rfl⟩ ⟨h,hs,he,hr,hl,_⟩
  rcases vs with _|⟨x,_|⟨y,_|vs⟩⟩ <;> try contradiction
  generalize hw : REVERSE ws = zs at hr
  rcases zs with _|⟨u,_|⟨v,_|zs⟩⟩ <;> simp [LIST_REL] at hr
  obtain ⟨hu,hv⟩ := hr
  dsimp only [flatSem.do_app] at h
  split at h <;> try contradiction
  rename_i r ht
  cases h
  refine ⟨.Rval [closSem.Boolv r],t1,?_,hs,And.intro (early_v_rel_Boolv.mpr rfl) trivial⟩
  have dest {a : flatSem.v} {l : ast.lit} (ha : flatSem.dest_Litv a = some l) :
      a = .Litv l := by cases a <;> simp [flatSem.dest_Litv] at ha; rw [ha]
  have rng {i : Nat} (hi : i < 256) : 0 ≤ Int.ofNat i ∧ Int.ofNat i < 256 := by
    change 0 ≤ (i : Int) ∧ (i : Int) < 256
    omega
  have decode (s : mlstring) :
      mlstring.implode (MAP (CHR ∘ w2n) (MAP (n2w ∘ ORD) (explode s) : List word8)) = s :=
    bytes_to_mlstring_explode s
  cases test with
  | Equal =>
    simp only [flatSem.do_test] at ht
    split at ht <;> try solve | cases ht
    rename_i check
    rcases ty with _|_|_|_|(_|_)|_
    all_goals simp only [flatSem.check_type] at check
    case BoolT =>
      rcases check with ⟨rfl|rfl,rfl|rfl⟩ <;> rw [early_v_rel_Boolv] at hu hv <;> subst u <;> subst v
      all_goals
        simp [flatSem.Boolv,flatSem.do_cmp,flatSem.do_cmp_list,flatSem.ctor_same_type,
          semanticPrimitives.compare_int,true_tag,false_tag] at ht
        simp only [compile_op]
        apply eval_op he (by simp) (by simp)
        simp [hw,closSem.do_app,closSem.Boolv,true_tag,false_tag,ht]
    all_goals
      obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := check
      cases hu; cases hv
      simp [flatSem.do_cmp,semanticPrimitives.compare_lit,flatSem.the_Litv_Float64] at ht
      rw [← ht]
      simp only [compile_op]
      apply eval_op he (by simp) (by simp)
    · simp [hw,closSem.do_app,closSem.do_cmp]
    · have ok := And.intro (rng (i := ORD a) a.val.isLt) (rng (i := ORD b) b.val.isLt)
      rw [and_assoc] at ok
      simp only [hw,closSem.do_app,closSem.do_word_app,if_pos ok,semanticPrimitives.compare_int_eq_zero]
      rfl
    · simp [hw,closSem.do_app,closSem.do_cmp,bytes_to_mlstring_explode,semanticPrimitives.compare_lit]
    · have ok := And.intro (rng (w2n_lt_256 a)) (rng (w2n_lt_256 b))
      rw [and_assoc] at ok
      simp only [hw,closSem.do_app,closSem.do_word_app,if_pos ok,semanticPrimitives.compare_int_eq_zero]
      rfl
    · simp [hw,closSem.do_app,closSem.do_cmp]
    · rw [hw]; rfl
  | Compare cmp =>
    simp only [flatSem.do_test] at ht
    split at ht <;> try solve | cases ht
    all_goals
      rename_i a b hx hy _
      obtain rfl := dest hx
      obtain rfl := dest hy
      cases hu; cases hv; cases ht
    · cases cmp <;> simp only [compile_op] <;> apply eval_op he (by simp) (by simp) <;> rw [hw] <;> rfl
    · have ok := And.intro (rng (i := ORD a) a.val.isLt) (rng (i := ORD b) b.val.isLt)
      rw [and_assoc] at ok
      simp only [compile_op]
      apply eval_op he (by simp) (by simp)
      simp only [hw,closSem.do_app,closSem.do_word_app,if_pos ok,early_imp_cmp_eq_num_cmp]
    · have ok := And.intro (rng (w2n_lt_256 a)) (rng (w2n_lt_256 b))
      rw [and_assoc] at ok
      simp only [compile_op]
      apply eval_op he (by simp) (by simp)
      simp only [hw,closSem.do_app,closSem.do_word_app,if_pos ok,early_imp_cmp_eq_num_cmp]
    · cases cmp <;> simp only [compile_op] <;> apply eval_op he (by simp) (by simp) <;> rw [hw] <;> rfl
    · simp only [compile_op]
      apply eval_op he (by simp) (by simp)
      simp only [hw,closSem.do_app,decode]
  | AltCompare cmp =>
    simp only [flatSem.do_test] at ht
    split at ht <;> try solve | cases ht
    all_goals
      rename_i a b hx hy _
      obtain rfl := dest hx
      obtain rfl := dest hy
      cases hu; cases hv; cases ht
    simp only [compile_op]
    apply eval_op he (by simp) (by simp)
    simp only [hw,closSem.do_app,decode]

theorem early_evaluate_compile_smallnum_arith {κ φ : Type} {xs : List closLang.exp}
    {db witnesses : List closSem.v} {t t1 : closSem.state κ φ} {i1 i2 result : Int}
    {bound : Option Nat} {a : ast.arith} {tt : backend_common.tra} :
    closSem.evaluate (xs, db, t) = (.Rval (witnesses ++ [.Number i2, .Number i1]), t1) ∧
      backendProps.unsafe_index_bound (closSem.smallnum_witness_length t1.refs) witnesses =
        some bound ∧
      semanticPrimitives.do_arith a .IntT [.Litv (.IntLit i1), .Litv (.IntLit i2)] =
        some (.inr (.Litv (.IntLit result))) ∧
      semanticPrimitives.index_in_bounds bound i1 ∧ semanticPrimitives.index_in_bounds bound i2 ∧
      semanticPrimitives.index_in_bounds bound result →
    closSem.evaluate ([compile_smallnum_arith tt a xs], db, t) = (.Rval [.Number result], t1) := by
  rintro ⟨he,hb,ha,hx,hy,hz⟩
  exact arith_success he hb ha hx hy hz

theorem early_evaluate_compile_smallnum_arith_exn {κ φ : Type} {xs : List closLang.exp}
    {db witnesses : List closSem.v} {t t1 : closSem.state κ φ} {i1 i2 : Int}
    {bound : Option Nat} {a : ast.arith} {exn : semanticPrimitives.v} {tt : backend_common.tra} :
    closSem.evaluate (xs, db, t) = (.Rval (witnesses ++ [.Number i2, .Number i1]), t1) ∧
      backendProps.unsafe_index_bound (closSem.smallnum_witness_length t1.refs) witnesses =
        some bound ∧
      semanticPrimitives.do_arith a .IntT [.Litv (.IntLit i1), .Litv (.IntLit i2)] =
        some (.inl exn) ∧
      semanticPrimitives.index_in_bounds bound i1 ∧ semanticPrimitives.index_in_bounds bound i2 →
    closSem.evaluate ([compile_smallnum_arith tt a xs], db, t) =
      (.Rerr (.Rraise (.Block (runtime_exn_tag div_tag) [])), t1) := by
  rintro ⟨he,hb,ha,_,hy⟩
  exact arith_exception he hb ha hy

theorem early_evaluate_compile_smallnum_test {κ φ : Type} {xs : List closLang.exp}
    {db witnesses : List closSem.v} {t t1 : closSem.state κ φ} {i1 i2 : Int}
    {bound : Option Nat} {test : ast.test} {result : Prop} {tt : backend_common.tra} :
    closSem.evaluate (xs, db, t) = (.Rval (witnesses ++ [.Number i2, .Number i1]), t1) ∧
      backendProps.unsafe_index_bound (closSem.smallnum_witness_length t1.refs) witnesses =
        some bound ∧
      semanticPrimitives.do_test test .IntT (.Litv (.IntLit i1)) (.Litv (.IntLit i2)) =
        .Eq_val result ∧
      semanticPrimitives.index_in_bounds bound i1 ∧ semanticPrimitives.index_in_bounds bound i2 →
    closSem.evaluate ([compile_smallnum_test tt test xs], db, t) =
      (.Rval [closSem.Boolv result], t1) := by
  rintro ⟨he,hb,ha,hx,hy⟩
  exact small_test he hb ha hx hy

theorem early_op_unsafe_arith {κ φ : Type} {op : flatLang.op} {s1 s2 : flatSem.state κ φ}
    {vs : List flatSem.v} {res2 : semanticPrimitives.result flatSem.v flatSem.v}
    {t t1 : closSem.state κ φ} {xs : List closLang.exp} {db ws : List closSem.v}
    {tt : backend_common.tra} :
    (∃ a, op = .Src (.UnsafeIndexArith a)) →
    flatSem.do_app s1 op vs = some (s2, res2) ∧ state_rel s1 t1 ∧
      closSem.evaluate (xs, db, t) = (.Rval ws, t1) ∧ LIST_REL v_rel vs (REVERSE ws) ∧
      LENGTH xs = LENGTH vs ∧ op ≠ .Src .Opapp ∧ op ≠ .Src (.ThunkOp .ForceThunk) →
    ∃ res2' t1, closSem.evaluate ([compile_op tt op xs], db, t) = (res2', t1) ∧ state_rel s2 t1 ∧
      semanticPrimitivesProps.result_rel (LIST_REL v_rel) v_rel (evaluate.list_result res2) res2' := by
  rintro ⟨a,rfl⟩ ⟨h,hs,he,hr,hl,_⟩
  rcases vs with _|⟨x,vs⟩ <;> try contradiction
  cases x <;> try contradiction
  rename_i x
  cases x <;> try contradiction
  rcases vs with _|⟨y,vs⟩ <;> try contradiction
  cases y <;> try contradiction
  rename_i y
  cases y <;> try contradiction
  rename_i i j
  generalize hw : REVERSE ws = zs at hr
  rcases zs with _|⟨z,_|⟨w,zs⟩⟩ <;> simp only [LIST_REL, and_false] at hr
  obtain ⟨hi,hj,hr⟩ := hr
  cases hi; cases hj
  dsimp only [flatSem.do_app] at h
  split at h <;> try contradiction
  rename_i b hb
  split at h <;> try contradiction
  rename_i hij
  have hrev : LIST_REL v_rel (REVERSE vs) (REVERSE zs) := by
    rcases vs with _|⟨v,_|⟨v',vs⟩⟩
    · cases zs <;> simp [LIST_REL, REVERSE] at hr ⊢ <;> assumption
    · rcases zs with _|⟨z,_|zs⟩ <;> simp [LIST_REL, REVERSE] at hr ⊢ <;> assumption
    · simp [backendProps.unsafe_index_bound] at hb
  obtain ⟨lim,hwit,hlen,hbound⟩ := smallnum_args_bound ⟨hs,hrev,hb⟩
  have hws := congrArg List.reverse hw
  simp [REVERSE] at hws
  rw [hws] at he
  change vs.length < 2 at hlen
  simp only [compile_op]
  rw [compile_unsafe_index_arity (by simp at hl; omega)]
  split at h <;> try contradiction
  · rename_i n ha
    split at h <;> try contradiction
    rename_i hn
    cases h
    refine ⟨_,_,early_evaluate_compile_smallnum_arith ⟨he,hwit,ha,hbound _ hij.1,hbound _ hij.2,hbound _ hn⟩,hs,?_⟩
    exact And.intro v_rel.lit_int trivial
  · rename_i ex ha
    cases h
    refine ⟨_,_,early_evaluate_compile_smallnum_arith_exn ⟨he,hwit,ha,hbound _ hij.1,hbound _ hij.2⟩,hs,?_⟩
    exact v_rel.conv_some rfl (by simp)

theorem early_op_unsafe_test {κ φ : Type} {op : flatLang.op} {s1 s2 : flatSem.state κ φ}
    {vs : List flatSem.v} {res2 : semanticPrimitives.result flatSem.v flatSem.v}
    {t t1 : closSem.state κ φ} {xs : List closLang.exp} {db ws : List closSem.v}
    {tt : backend_common.tra} :
    (∃ test, op = .Src (.UnsafeIndexTest test)) →
    flatSem.do_app s1 op vs = some (s2, res2) ∧ state_rel s1 t1 ∧
      closSem.evaluate (xs, db, t) = (.Rval ws, t1) ∧ LIST_REL v_rel vs (REVERSE ws) ∧
      LENGTH xs = LENGTH vs ∧ op ≠ .Src .Opapp ∧ op ≠ .Src (.ThunkOp .ForceThunk) →
    ∃ res2' t1, closSem.evaluate ([compile_op tt op xs], db, t) = (res2', t1) ∧ state_rel s2 t1 ∧
      semanticPrimitivesProps.result_rel (LIST_REL v_rel) v_rel (evaluate.list_result res2) res2' := by
  rintro ⟨a,rfl⟩ ⟨h,hs,he,hr,hl,_⟩
  rcases vs with _|⟨x,vs⟩ <;> try contradiction
  cases x <;> try contradiction
  rename_i x
  cases x <;> try contradiction
  rcases vs with _|⟨y,vs⟩ <;> try contradiction
  cases y <;> try contradiction
  rename_i y
  cases y <;> try contradiction
  rename_i i j
  generalize hw : REVERSE ws = zs at hr
  rcases zs with _|⟨z,_|⟨w,zs⟩⟩ <;> simp only [LIST_REL, and_false] at hr
  obtain ⟨hi,hj,hr⟩ := hr
  cases hi; cases hj
  dsimp only [flatSem.do_app] at h
  split at h <;> try contradiction
  rename_i b hb
  split at h <;> try contradiction
  rename_i hij
  have hrev : LIST_REL v_rel (REVERSE vs) (REVERSE zs) := by
    rcases vs with _|⟨v,_|⟨v',vs⟩⟩
    · cases zs <;> simp [LIST_REL, REVERSE] at hr ⊢ <;> assumption
    · rcases zs with _|⟨z,_|zs⟩ <;> simp [LIST_REL, REVERSE] at hr ⊢ <;> assumption
    · simp [backendProps.unsafe_index_bound] at hb
  obtain ⟨lim,hwit,hlen,hbound⟩ := smallnum_args_bound ⟨hs,hrev,hb⟩
  have hws := congrArg List.reverse hw
  simp [REVERSE] at hws
  rw [hws] at he
  change vs.length < 2 at hlen
  simp only [compile_op]
  rw [compile_unsafe_index_arity (by simp at hl; omega)]
  split at h <;> try contradiction
  rename_i r ha
  cases h
  refine ⟨_,_,early_evaluate_compile_smallnum_test ⟨he,hwit,ha,hbound _ hij.1,hbound _ hij.2⟩,hs,?_⟩
  simp [semanticPrimitivesProps.result_rel,evaluate.list_result,LIST_REL,early_v_rel_Boolv]

theorem early_op_ffi {κ φ : Type} {op : flatLang.op} {s1 s2 : flatSem.state κ φ}
    {vs : List flatSem.v} {res2 : semanticPrimitives.result flatSem.v flatSem.v}
    {t t1 : closSem.state κ φ} {xs : List closLang.exp} {db ws : List closSem.v}
    {tt : backend_common.tra} :
    (∃ n, op = .Src (.FFI n)) →
    flatSem.do_app s1 op vs = some (s2, res2) ∧ state_rel s1 t1 ∧
      closSem.evaluate (xs, db, t) = (.Rval ws, t1) ∧ LIST_REL v_rel vs (REVERSE ws) ∧
      LENGTH xs = LENGTH vs ∧ op ≠ .Src .Opapp ∧ op ≠ .Src (.ThunkOp .ForceThunk) →
    ∃ res2' t1, closSem.evaluate ([compile_op tt op xs], db, t) = (res2', t1) ∧ state_rel s2 t1 ∧
      semanticPrimitivesProps.result_rel (LIST_REL v_rel) v_rel (evaluate.list_result res2) res2' := by
  rintro ⟨n,rfl⟩ ⟨h,hs,he,hr,hl,_⟩
  rcases vs with _|⟨x,vs⟩ <;> try contradiction
  cases x <;> try contradiction
  rename_i x
  cases x <;> try contradiction
  rcases vs with _|⟨y,vs⟩ <;> try contradiction
  cases y <;> try contradiction
  cases vs <;> try contradiction
  rename_i str b ptr
  generalize hw : REVERSE ws = zs at hr
  rcases zs with _|⟨z,_|⟨w,_|zs⟩⟩ <;> simp [LIST_REL] at hr
  obtain ⟨hz,hw'⟩ := hr
  cases hz; cases hw'
  dsimp only [flatSem.do_app] at h
  split at h <;> try contradiction
  rename_i bytes hb
  have hbt := lookup_byte_array ⟨hs,hb⟩
  simp only [compile_op]
  rw [(closSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.2.2.1]
  split at h
  · rename_i f bytes' hf
    split at h <;> try contradiction
    rename_i rs ha
    cases h
    simp [semanticPrimitives.store_assign] at ha
    obtain ⟨⟨hp,_⟩,rfl⟩ := ha
    refine ⟨.Rval [closSem.Unit],{t1 with refs := FUPDATE t1.refs (ptr,.ByteArray bytes'), ffi := f},
      ?_,⟨hs.1,rfl,hs.2.2.1,?_,hs.2.2.2.2⟩,And.intro (early_v_rel_Unitv.mpr rfl) trivial⟩
    · simp [he,hw,closSem.do_app,hbt,← hs.2.1,hf]
    · intro i
      simp only [update_len,update_get _ _ _ _ hp,FLOOKUP,FUPDATE]
      by_cases hi : i = ptr
      · subst i; simp [Nat.not_le.mpr hp]
      · simp only [if_neg hi]
        exact hs.2.2.2.1 i
  · rename_i oc hf
    cases h
    refine ⟨.Rerr (.Rabort (.Rffi_error oc)),t1,?_,hs,rfl⟩
    simp [he,hw,closSem.do_app,hbt,← hs.2.1,hf]

theorem early_op_id {κ φ : Type} {op : flatLang.op} {s1 s2 : flatSem.state κ φ}
    {vs : List flatSem.v} {res2 : semanticPrimitives.result flatSem.v flatSem.v}
    {t t1 : closSem.state κ φ} {xs : List closLang.exp} {db ws : List closSem.v}
    {tt : backend_common.tra} :
    op = .Id →
    flatSem.do_app s1 op vs = some (s2, res2) ∧ state_rel s1 t1 ∧
      closSem.evaluate (xs, db, t) = (.Rval ws, t1) ∧ LIST_REL v_rel vs (REVERSE ws) ∧
      LENGTH xs = LENGTH vs ∧ op ≠ .Src .Opapp ∧ op ≠ .Src (.ThunkOp .ForceThunk) →
    ∃ res2' t1, closSem.evaluate ([compile_op tt op xs], db, t) = (res2', t1) ∧ state_rel s2 t1 ∧
      semanticPrimitivesProps.result_rel (LIST_REL v_rel) v_rel (evaluate.list_result res2) res2' := by
  rintro rfl ⟨h,hs,he,hr,hl,_⟩
  rcases vs with _ | ⟨v,_|vs⟩ <;> try contradiction
  change some (s1,semanticPrimitives.Rval v) = some (s2,res2) at h
  cases h
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp hl
  have hw := ((LIST_REL_EL ..).mp hr).1
  simp [REVERSE] at hw
  obtain ⟨w,rfl⟩ := List.length_eq_one_iff.mp hw.symm
  simp [REVERSE,LIST_REL] at hr
  exact ⟨_,_,he,hs,by simp [semanticPrimitivesProps.result_rel, evaluate.list_result,LIST_REL,hr]⟩

theorem early_op_eval {κ φ : Type} {op : flatLang.op} {s1 s2 : flatSem.state κ φ}
    {vs : List flatSem.v} {res2 : semanticPrimitives.result flatSem.v flatSem.v}
    {t t1 : closSem.state κ φ} {xs : List closLang.exp} {db ws : List closSem.v}
    {tt : backend_common.tra} :
    op = .Src .Eval →
    flatSem.do_app s1 op vs = some (s2, res2) ∧ state_rel s1 t1 ∧
      closSem.evaluate (xs, db, t) = (.Rval ws, t1) ∧ LIST_REL v_rel vs (REVERSE ws) ∧
      LENGTH xs = LENGTH vs ∧ op ≠ .Src .Opapp ∧ op ≠ .Src (.ThunkOp .ForceThunk) →
    ∃ res2' t1, closSem.evaluate ([compile_op tt op xs], db, t) = (res2', t1) ∧ state_rel s2 t1 ∧
      semanticPrimitivesProps.result_rel (LIST_REL v_rel) v_rel (evaluate.list_result res2) res2' := by
  rintro rfl ⟨h,_⟩
  contradiction

theorem early_op_thunk {κ φ : Type} {op : flatLang.op} {s1 s2 : flatSem.state κ φ}
    {vs : List flatSem.v} {res2 : semanticPrimitives.result flatSem.v flatSem.v}
    {t t1 : closSem.state κ φ} {xs : List closLang.exp} {db ws : List closSem.v}
    {tt : backend_common.tra} :
    ∀ th_op : ast.thunk_op, op = .Src (.ThunkOp th_op) →
    flatSem.do_app s1 op vs = some (s2, res2) ∧ state_rel s1 t1 ∧
      closSem.evaluate (xs, db, t) = (.Rval ws, t1) ∧ LIST_REL v_rel vs (REVERSE ws) ∧
      LENGTH xs = LENGTH vs ∧ op ≠ .Src .Opapp ∧ op ≠ .Src (.ThunkOp .ForceThunk) →
    ∃ res2' t1, closSem.evaluate ([compile_op tt op xs], db, t) = (res2', t1) ∧ state_rel s2 t1 ∧
      semanticPrimitivesProps.result_rel (LIST_REL v_rel) v_rel (evaluate.list_result res2) res2' := by
  rintro th rfl ⟨h,hs,he,hr,hl,_,hne⟩
  have good {m : ast.thunk_mode} {x : flatSem.v} {y : closSem.v}
      (hr : v_rel x y) (h : ¬flatSem.bad_thunk_update m x s1.refs) :
      ¬closSem.bad_thunk_update m y t1.refs := by
    rintro ⟨hm,hy⟩
    have hd : flatSem.dest_thunk [x] s1.refs = .NotThunk :=
      Classical.byContradiction (fun hn => h ⟨hm,hn⟩)
    apply hy
    cases hr <;> try rfl
    rename_i n b
    cases hh : semanticPrimitives.store_lookup n s1.refs with
    | none => simp [flatSem.dest_thunk,hh] at hd
    | some z =>
      cases z with
      | Refv a =>
        obtain ⟨w,hw,_⟩ := lookup_refv ⟨hs,hh⟩
        simp [closSem.dest_thunk,hw]
      | Varray xs =>
        obtain ⟨w,hw,_⟩ := lookup_array ⟨hs,hh⟩
        simp [closSem.dest_thunk,hw]
      | W8array bs => simp [closSem.dest_thunk,lookup_byte_array ⟨hs,hh⟩]
      | Thunk mode a =>
        cases mode <;> by_cases hb : b <;> simp [flatSem.dest_thunk,hh,hb] at hd
  generalize hw : REVERSE ws = zs at hr
  simp only [compile_op]
  rw [(closSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.2.2.1]
  cases th with
  | ForceThunk => contradiction
  | AllocThunk m =>
    rcases vs with _|⟨x,_|vs⟩ <;> try contradiction
    rcases zs with _|⟨y,_|zs⟩ <;> simp [LIST_REL] at hr
    dsimp only [flatSem.do_app,semanticPrimitives.store_alloc] at h
    split at h <;> try contradiction
    rename_i hn
    cases h
    refine ⟨.Rval [.RefPtr False (LENGTH s1.refs)],
      { t1 with refs := FUPDATE t1.refs (LENGTH s1.refs,.Thunk m y) },?_,
      ⟨hs.1,hs.2.1,hs.2.2.1,?_,hs.2.2.2.2⟩,And.intro v_rel.loc trivial⟩
    · have le : LEAST (fun ptr => ¬ (ptr ∈ FDOM t1.refs)) = LENGTH s1.refs := early_state_rel_LEAST hs
      simp only [he,hw,closSem.do_app,if_neg (good hr hn),le]
      simp
    · have last {α : Type} [Nonempty α] (as : List α) (a : α) :
          EL (LENGTH as) (as ++ [a]) = a := by
        induction as with
        | nil => rfl
        | cons x as ih => exact ih
      intro i
      have len : LENGTH (s1.refs ++ [.Thunk m x]) = LENGTH s1.refs + 1 := by simp
      simp only [len,FLOOKUP,FUPDATE]
      by_cases hi : i = LENGTH s1.refs
      · subst i; simp [last]; exact hr
      · simp only [if_neg hi]
        have old := hs.2.2.2.1 i
        by_cases lt : i < LENGTH s1.refs
        · rw [if_neg (by omega),el_append _ _ _ lt]
          rwa [if_neg (by omega)] at old
        · rw [if_pos (by omega)]
          rwa [if_pos (by omega)] at old
  | UpdateThunk m =>
    rcases vs with _|⟨v,vs⟩ <;> try contradiction
    cases v <;> try contradiction
    rename_i b ptr
    rcases vs with _|⟨x,_|vs⟩ <;> try contradiction
    rcases zs with _|⟨z,_|⟨y,_|zs⟩⟩ <;> simp [LIST_REL] at hr
    obtain ⟨hz,hr⟩ := hr
    cases hz
    dsimp only [flatSem.do_app] at h
    split at h <;> try contradiction
    rename_i hn
    split at h <;> try contradiction
    rename_i rs ha
    cases h
    simp [semanticPrimitives.store_assign] at ha
    obtain ⟨⟨hp,ht⟩,rfl⟩ := ha
    have old : ∃ w, semanticPrimitives.store_lookup ptr s1.refs = some (.Thunk .NotEvaluated w) := by
      simp [semanticPrimitives.store_lookup,hp]
      cases eq : EL ptr s1.refs <;> simp [eq,semanticPrimitives.store_v_same_type] at ht ⊢
      rename_i mode a
      cases mode <;> simp_all
    obtain ⟨w,hw'⟩ := old
    obtain ⟨w',hw'',_⟩ := lookup_thunk ⟨hs,hw'⟩
    refine ⟨.Rval [closSem.Unit],{t1 with refs := FUPDATE t1.refs (ptr,.Thunk m y)},?_,
      ⟨hs.1,hs.2.1,hs.2.2.1,?_,hs.2.2.2.2⟩,And.intro (v_rel.conv_none rfl (by simp)) trivial⟩
    · have hb : ¬b := fun h => hn (.inl h)
      have hg := good (m := m) hr (fun h => hn (.inr h))
      simp [he,hw,closSem.do_app,hb,hg,hw'']
    · intro i
      simp only [update_len,update_get _ _ _ _ hp,FLOOKUP,FUPDATE]
      by_cases hi : i = ptr
      · subst i; simp [Nat.not_le.mpr hp]; exact hr
      · simp only [if_neg hi]
        exact hs.2.2.2.1 i

theorem early_scan_MAP_ORD :
    ∀ (neq : Prop) (cs : List char) (c : char),
      LENGTH (SPLITP (fun w : word8 => (w = n2w (ORD c)) ↔ ¬ neq) (MAP (n2w ∘ ORD) cs)).1 =
        LENGTH (SPLITP (fun x => (x = c) ↔ ¬ neq) cs).1 := by
  intro neq cs c
  induction cs with
  | nil => rfl
  | cons a cs ih =>
    have eq : (n2w (ORD a) : word8) = n2w (ORD c) ↔ a = c := by
      simpa [MAP] using early_MAP_n2w_ORD_eq [a] [c]
    simp only [MAP,List.map_cons,Function.comp_apply,SPLITP,eq] at *
    split <;> simp [ih]

theorem early_op_scan {κ φ : Type} {op : flatLang.op} {s1 s2 : flatSem.state κ φ}
    {vs : List flatSem.v} {res2 : semanticPrimitives.result flatSem.v flatSem.v}
    {t t1 : closSem.state κ φ} {xs : List closLang.exp} {db ws : List closSem.v}
    {tt : backend_common.tra} :
    op = .Src .Aw8ScanEq ∨ op = .Src .Aw8ScanNeq ∨ op = .Src .StrScanEq ∨
      op = .Src .StrScanNeq →
    flatSem.do_app s1 op vs = some (s2, res2) ∧ state_rel s1 t1 ∧
      closSem.evaluate (xs, db, t) = (.Rval ws, t1) ∧ LIST_REL v_rel vs (REVERSE ws) ∧
      LENGTH xs = LENGTH vs ∧ op ≠ .Src .Opapp ∧ op ≠ .Src (.ThunkOp .ForceThunk) →
    ∃ res2' t1, closSem.evaluate ([compile_op tt op xs], db, t) = (res2', t1) ∧ state_rel s2 t1 ∧
      semanticPrimitivesProps.result_rel (LIST_REL v_rel) v_rel (evaluate.list_result res2) res2' := by
  rintro (rfl|rfl|rfl|rfl) ⟨h,hs,he,hr,hl,_⟩
  all_goals
    rcases vs with _|⟨x,vs⟩ <;> try contradiction
    cases x <;> try contradiction
    rename_i x
    cases x <;> try contradiction
    rename_i a
    rcases vs with _|⟨x,vs⟩ <;> try contradiction
    cases x <;> try contradiction
    rename_i x
    cases x <;> try contradiction
    rename_i b
    rcases vs with _|⟨x,vs⟩ <;> try contradiction
    cases x <;> try contradiction
    rename_i x
    cases x <;> try contradiction
    rename_i w
    rcases vs with _|⟨x,vs⟩ <;> try contradiction
    cases x <;> try contradiction
    first
      | rename_i flag ptr; guard_hyp ptr : Nat
      | rename_i x; cases x <;> try contradiction
    cases vs <;> try contradiction
    generalize hw : REVERSE ws = zs at hr
    rcases zs with _|⟨z,_|⟨u,_|⟨v,_|⟨y,_|zs⟩⟩⟩⟩ <;> simp [LIST_REL] at hr
    obtain ⟨hz,hu,hv,hy⟩ := hr
    cases hz; cases hu; cases hv; cases hy
    have hws := congrArg List.reverse hw
    simp [REVERSE] at hws
    subst ws
    simp only [compile_op]
    dsimp only [flatSem.do_app] at h
    first
      | guard_hyp w : word8
        split at h <;> try contradiction
        rename_i bytes hb
        have hbt := lookup_byte_array ⟨hs,hb⟩
        have chk (j : Int) : closSem.do_app (.MemOp (.BoundsCheckByte True)) [.RefPtr flag ptr,.Number j] t1 =
            .Rval (closSem.Boolv (0 ≤ j ∧ j ≤ (LENGTH bytes : Int)),t1) := by
          simp [closSem.do_app,hbt]
        rw [eval_scan he (chk a) (chk b)]
      | rename_i str
        have hl' : LENGTH (MAP (n2w ∘ ORD) (explode str) : List word8) = mlstring.strlen str := by
          cases str; simp [MAP,mlstring.strlen,mlstring.explode_implode,LENGTH]
        have chk (j : Int) : closSem.do_app (.MemOp (.BoundsCheckByte True))
            [.ByteVector (MAP (n2w ∘ ORD) (explode str)),.Number j] t1 =
            .Rval (closSem.Boolv (0 ≤ j ∧ j ≤ (mlstring.strlen str : Int)),t1) := by
          simp only [closSem.do_app,if_true,hl']
        rw [eval_scan he (chk a) (chk b)]
    simp only [and_assoc]
    split at h
    · rename_i hi
      cases h
      rw [if_pos hi]
      refine ⟨.Rval [.Number _],t1,?_,hs,And.intro v_rel.lit_int trivial⟩
      apply eval_op he (by simp) (by simp)
      obtain ⟨ha,h1,hb',h2⟩ := hi
      first
        | guard_hyp w : word8
          have hwlt : (w2n w : Int) < 256 := by have := w2n_lt_256 w; omega
          simp [REVERSE,closSem.do_app,hbt,ha,h1,hb',h2,hwlt,word_roundtrip,ne_eq]
        | guard_hyp w : char
          have hwlt : (ORD w : Int) < 256 := by have : ORD w < 256 := w.val.isLt; omega
          have iw : i2w (ORD w : Int) = (n2w (ORD w) : word8) := by
            have hn : Num (ORD w : Int) = ORD w := Int.ofNat_inj.mp (num_cast (Int.natCast_nonneg _))
            rw [i2w,if_neg (Int.not_lt.mpr (Int.natCast_nonneg _)),hn]
          have eq (neq : Prop) := early_scan_MAP_ORD neq (DROP (Num a) (TAKE (Num b) (explode str))) w
          have grab : DROP (Num a) (TAKE (Num b) (MAP (n2w ∘ ORD) (explode str) : List word8)) =
              MAP (n2w ∘ ORD) (DROP (Num a) (TAKE (Num b) (explode str))) := by
            simp [DROP,TAKE,MAP]
          simp only [REVERSE,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
            closSem.do_app,hl',iw,grab,eq]
          simp [ha,h1,hb',h2,hwlt,mlstring.scan_eq,mlstring.scan_neq,ne_eq]
    · rename_i hi
      cases h
      rw [if_neg hi]
      exact ⟨_,_,rfl,hs,v_rel.conv_some rfl (by simp)⟩

theorem early_compile_op_correct {κ φ : Type} {op : flatLang.op} {s1 s2 : flatSem.state κ φ}
    {vs : List flatSem.v} {res2 : semanticPrimitives.result flatSem.v flatSem.v}
    {t t1 : closSem.state κ φ} {xs : List closLang.exp} {db ws : List closSem.v}
    {tt : backend_common.tra} :
    flatSem.do_app s1 op vs = some (s2, res2) ∧ state_rel s1 t1 ∧
      closSem.evaluate (xs, db, t) = (.Rval ws, t1) ∧ LIST_REL v_rel vs (REVERSE ws) ∧
      LENGTH xs = LENGTH vs ∧ op ≠ .Src .Opapp ∧ op ≠ .Src (.ThunkOp .ForceThunk) →
    ∃ res2' t1, closSem.evaluate ([compile_op tt op xs], db, t) = (res2', t1) ∧ state_rel s2 t1 ∧
      semanticPrimitivesProps.result_rel (LIST_REL v_rel) v_rel (evaluate.list_result res2) res2' := by
  intro h
  cases op
  case' Src src => cases src
  case Opref => exact early_op_refs (by simp) h
  case El => exact early_op_refs (by simp) h
  case Opassign => exact early_op_refs (by simp) h
  case Aw8length => exact early_op_byte_arrays (by simp) h
  case Aw8alloc => exact early_op_byte_arrays (by simp) h
  case Aw8sub_unsafe => exact early_op_byte_arrays (by simp) h
  case Aw8sub => exact early_op_byte_arrays (by simp) h
  case Aw8update_unsafe => exact early_op_byte_arrays (by simp) h
  case Aw8update => exact early_op_byte_arrays (by simp) h
  case Aw8subBit_unsafe => exact early_op_byte_bits (by simp) h
  case Aw8updateBit_unsafe => exact early_op_byte_bits (by simp) h
  case Aw8subBit => exact early_op_byte_bits_safe (by simp) h
  case Aw8updateBit => exact early_op_byte_bits_safe (by simp) h
  case CopyVecVec => exact early_op_word_copy (by simp) h
  case CopyVecArr => exact early_op_word_copy (by simp) h
  case CopyArrVec => exact early_op_word_copy (by simp) h
  case CopyArrArr => exact early_op_word_copy (by simp) h
  case CopyStrAw8 => exact early_op_byte_copy (by simp) h
  case CopyAw8Str => exact early_op_byte_copy (by simp) h
  case CopyAw8Aw8 => exact early_op_byte_copy (by simp) h
  case CopyStrStr => exact early_op_byte_copy (by simp) h
  case XorAw8Str_unsafe => exact early_op_byte_copy (by simp) h
  case PtrEq => exact early_op_eq_gc (by simp) h
  case ConfigGC => exact early_op_eq_gc (by simp) h
  case Equality => exact early_op_eq_gc (by simp) h
  case PolyCompare => exact early_op_eq_gc (by simp) h
  case Explode => exact early_op_str (by simp) h
  case Implode => exact early_op_str (by simp) h
  case Strlen => exact early_op_str (by simp) h
  case Strsub => exact early_op_str (by simp) h
  case Strcat => exact early_op_str (by simp) h
  case Strsub_unsafe => exact early_op_str_unsafe rfl h
  case GlobalVarLookup => exact early_op_globals (by simp) h
  case GlobalVarInit => exact early_op_globals (by simp) h
  case GlobalVarAlloc => exact early_op_globals (by simp) h
  case Vlength => exact early_op_vectors (by simp) h
  case Vsub => exact early_op_vectors (by simp) h
  case Vsub_unsafe => exact early_op_vectors (by simp) h
  case VfromList => exact early_op_vectors (by simp) h
  case Aalloc => exact early_op_arrays (by simp) h
  case AallocFixed => exact early_op_arrays (by simp) h
  case Asub_unsafe => exact early_op_arrays (by simp) h
  case Asub => exact early_op_arrays (by simp) h
  case Alength => exact early_op_arrays (by simp) h
  case Aupdate_unsafe => exact early_op_arrays (by simp) h
  case Aupdate => exact early_op_arrays (by simp) h
  case TagLenEq => exact early_op_blocks (by simp) h
  case LenEq => exact early_op_blocks (by simp) h
  case ListAppend => exact early_op_blocks (by simp) h
  case Arith => exact early_op_arith (by simp) h
  case FromTo => exact early_op_from_to (by simp) h
  case Test => exact early_op_test (by simp) h
  case UnsafeIndexArith => exact early_op_unsafe_arith (by simp) h
  case UnsafeIndexTest => exact early_op_unsafe_test (by simp) h
  case FFI => exact early_op_ffi (by simp) h
  case Id => exact early_op_id rfl h
  case Eval => exact early_op_eval rfl h
  case ThunkOp => exact early_op_thunk _ rfl h
  case Aw8ScanEq => exact early_op_scan (by simp) h
  case Aw8ScanNeq => exact early_op_scan (by simp) h
  case StrScanEq => exact early_op_scan (by simp) h
  case StrScanNeq => exact early_op_scan (by simp) h
  case Opapp => exact False.elim (h.2.2.2.2.2.1 rfl)
  all_goals have hh := h.1; contradiction

theorem early_v_rel_to_words {α : Type} [Nonempty α] :
    ∀ (x : flatSem.v) (y : closSem.v) (xs : List word64),
      v_rel x y ∧ flatSem.v_to_words x = some xs →
      ∃ _ys : α, closSem.v_to_words y = some xs := by
  rintro x y xs ⟨hv,h⟩
  have hx : flatSem.v_to_list x = some (MAP (flatSem.v.Litv ∘ ast.lit.Word64) xs) := by
    unfold flatSem.v_to_words option_some at h
    split at h
    · rename_i he
      cases h
      exact Classical.epsilon_spec he
    · contradiction
  obtain ⟨ys,hy,hr⟩ := v_rel_to_list _ _ _ ⟨hv,hx⟩
  have lift (ls : List word64) (ws : List closSem.v)
      (h : LIST_REL v_rel (MAP (flatSem.v.Litv ∘ ast.lit.Word64) ls) ws) :
      ws = MAP closSem.v.Word64 ls := by
    induction ls generalizing ws with
    | nil => cases ws <;> simp [MAP,LIST_REL] at *
    | cons a ls ih =>
      cases ws <;> simp [MAP,LIST_REL] at *
      cases h.1
      exact ⟨rfl,ih _ h.2⟩
  rw [lift xs ys hr] at hy
  refine ⟨Classical.ofNonempty,?_⟩
  unfold closSem.v_to_words option_some
  split
  · rename_i he
    have h' := Classical.epsilon_spec he
    have heq := h'.symm.trans hy
    have inj : Function.Injective closSem.v.Word64 := by intro a b h; cases h; rfl
    have uniq (as bs : List word64) (h : MAP closSem.v.Word64 as = MAP closSem.v.Word64 bs) :
        as = bs := by
      induction as generalizing bs with
      | nil => cases bs <;> simp [MAP] at h ⊢
      | cons a as ih =>
        cases bs with
        | nil => simp [MAP] at h
        | cons b bs =>
          simp only [MAP,List.map_cons,List.cons.injEq] at h
          rw [inj h.1,ih _ h.2]
    exact congrArg some (uniq _ _ (Option.some.inj heq))
  · exact False.elim (by rename_i hn; exact hn ⟨xs,hy⟩)

theorem early_v_rel_to_mlstring :
    ∀ (x : flatSem.v) (y : closSem.v) (s : mlstring),
      v_rel x y ∧ flatSem.v_to_mlstring x = some s → closSem.v_to_mlstring y = some s := by
  rintro x y s ⟨hv,h⟩
  cases hv <;> simp [flatSem.v_to_mlstring] at h
  subst s; simp [closSem.v_to_mlstring,bytes_to_mlstring_explode]

theorem early_do_eval_install {κ φ : Type} {xs : List flatSem.v} {ys : List closSem.v}
    {s : flatSem.state κ φ} {t : closSem.state κ φ}
    {res : List flatLang.exp × flatSem.install_config κ × flatSem.v} :
    flatSem.do_eval xs s.eval_config = some res ∧ state_rel s t ∧ LIST_REL v_rel xs ys →
    ∃ (decs : List flatLang.exp) (exps : List closLang.exp)
      (eval_config : flatSem.install_config κ) (t' : closSem.state κ φ),
      state_rel { s with eval_config := eval_config,
                         ptr_eq_oracle := shift_seq 1 s.ptr_eq_oracle } t' ∧
      res = (decs, eval_config, flatSem.Unitv) ∧
      closSem.do_install ys t =
        (if t'.clock = 0 then (.Rerr (.Rabort .Rtimeout_error), t')
         else (.Rval (exps ++ compile [] [.Con .None none []]), closSem.dec_clock 1 t')) ∧
      no_Mat_decs decs ∧
      (∃ envv dsv, xs = [envv, dsv]) ∧
      (t'.clock ≠ 0 → exps = compile_decs decs) := by
  rintro ⟨h,hs,hr⟩
  rcases xs with _|⟨x,_|⟨y,_|xs⟩⟩ <;> try simp [flatSem.do_eval] at h
  rcases ys with _|⟨u,_|⟨v,_|ys⟩⟩ <;> simp [LIST_REL] at hr
  cases hx : flatSem.v_to_mlstring x <;> simp [hx] at h
  cases hy : flatSem.v_to_words y <;> simp [hy] at h
  have hu := early_v_rel_to_mlstring _ _ _ ⟨hr.1,hx⟩
  obtain ⟨_,hv⟩ := early_v_rel_to_words (α := Unit) _ _ _ ⟨hr.2,hy⟩
  obtain ⟨ma,ff,cl,st,gl,gg,⟨hm,hco,hcc⟩,hp⟩ := hs
  generalize he : s.eval_config.compile_oracle 0 = q at h
  obtain ⟨cfg,decs⟩ := q
  simp only [he] at h
  have hcc' (c : κ) (d : List flatLang.exp) : s.eval_config.compile c d = t.compile c (inc_compile_decs' d) := by rw [hcc]; rfl
  rw [hcc'] at h
  cases hc : t.compile cfg (inc_compile_decs' decs) <;> simp [hc] at h
  rename_i z
  rcases z with ⟨bytes,data,cfg'⟩
  obtain ⟨ht,rfl⟩ := h
  let t' := { t with compile_oracle := shift_seq 1 t.compile_oracle,
                      ptr_eq_oracle := shift_seq 1 t.ptr_eq_oracle }
  let ec := { s.eval_config with compile_oracle := shift_seq 1 s.eval_config.compile_oracle }
  refine ⟨decs,compile_decs decs,ec,t',⟨ma,ff,cl,st,gl,gg,⟨fun i => hm (i+1),?_,hcc⟩,
    congrArg (shift_seq 1) hp⟩,rfl,?_,?_,⟨x,y,rfl⟩,fun _ => rfl⟩
  · change shift_seq 1 t.compile_oracle = _
    rw [hco]; rfl
  · have ho : t.compile_oracle 0 = (cfg,inc_compile_decs' decs) := by
      rw [hco,Function.comp_apply,he]; rfl
    have hn : (shift_seq 1 t.compile_oracle 0).1 = cfg' := by
      rw [hco]; exact ht.2.2.2
    have dis : DISJOINT (FDOM t.code) (LIST_TO_SET ([] : List Nat)) := by
      unfold DISJOINT
      funext n; simp [INTER,EMPTY,LIST_TO_SET]
    simp only [closSem.do_install,hu,hv,ho,hc,hn,ht.1,ht.2.1]
    simp [inc_compile_decs',compile_decs,compile,dis,MAP,ALL_DISTINCT,FUPDATE_LIST,t',closSem.dec_clock]
    split <;> simp_all only [Nat.zero_sub]
  · simpa [he] using hm 0

theorem early_rel_update_thunk {κ φ : Type} {s1 : flatSem.state κ φ} {s2 : closSem.state κ φ}
    {vs : List flatSem.v} {ys : List closSem.v} {v : Prop} {ptr : Nat}
    {refs1 : List (semanticPrimitives.store_v flatSem.v)} :
    state_rel s1 s2 ∧ LIST_REL v_rel vs ys →
    (flatSem.update_thunk [.Loc v ptr] s1.refs vs = some refs1 →
      ∃ refs2, closSem.update_thunk [.RefPtr v ptr] s2.refs ys = some refs2 ∧
        state_rel { s1 with refs := refs1 } { s2 with refs := refs2 }) := by
  rintro ⟨hs,hr⟩ hu
  rcases vs with _ | ⟨x, _ | xs⟩ <;> try simp [flatSem.update_thunk] at hu
  rcases ys with _ | ⟨y, _ | ys⟩ <;> simp [LIST_REL] at hr
  have hn : ¬v := by intro hv; simp [hv] at hu
  have hd : flatSem.dest_thunk [x] s1.refs = .NotThunk := by
    cases hx : flatSem.dest_thunk [x] s1.refs <;> simp_all
  have hy : closSem.dest_thunk [y] s2.refs = .NotThunk := by
    cases hr <;> try rfl
    rename_i n b
    cases h : semanticPrimitives.store_lookup n s1.refs with
    | none => simp [flatSem.dest_thunk,h] at hd
    | some z =>
      cases z with
      | Refv a =>
        obtain ⟨w,he,_⟩ := lookup_refv ⟨hs,h⟩
        simp [closSem.dest_thunk,he]
      | Varray xs =>
        obtain ⟨w,he,_⟩ := lookup_array ⟨hs,h⟩
        simp [closSem.dest_thunk,he]
      | W8array bs => simp [closSem.dest_thunk,lookup_byte_array ⟨hs,h⟩]
      | Thunk m a =>
        cases m <;> by_cases hb : b <;> simp [flatSem.dest_thunk,h,hb] at hd
  simp [hn,hd,semanticPrimitives.store_assign] at hu
  obtain ⟨⟨hp,ht⟩,rfl⟩ := hu
  have old : ∃ w, semanticPrimitives.store_lookup ptr s1.refs = some (.Thunk .NotEvaluated w) := by
    simp [semanticPrimitives.store_lookup,hp]
    cases he : EL ptr s1.refs <;> simp [he,semanticPrimitives.store_v_same_type] at ht ⊢
    rename_i m z
    cases m <;> simp_all
  obtain ⟨w,hw⟩ := old
  obtain ⟨w',hw',_⟩ := lookup_thunk ⟨hs,hw⟩
  simp only [closSem.update_thunk,if_neg hn,hy,closSem.store_thunk,hw']
  refine ⟨_,rfl,hs.1,hs.2.1,hs.2.2.1,?_,hs.2.2.2.2⟩
  intro i
  simp only [update_len,update_get _ _ _ _ hp,FLOOKUP,FUPDATE]
  by_cases hi : i = ptr
  · subst i; simp [Nat.not_le.mpr hp]; exact hr
  · simp only [if_neg hi]
    exact hs.2.2.2.1 i

-- Mutual simulation for expressions and declarations.

section
open semanticPrimitivesProps (result_rel exc_rel)
variable {κ φ : Type}
def sim (env : flatSem.environment flatSem.v) (s : flatSem.state κ φ) (es : List flatLang.exp) : Prop :=
  ∀ ⦃m db r s' t⦄, flatSem.evaluate env s es = (s',r) → state_rel s t → env_rel env m db →
    EVERY no_Mat es → r ≠ .Rerr (.Rabort .Rtype_error) →
    ∃ r' t', closSem.evaluate (compile m es,db,t) = (r',t') ∧ state_rel s' t' ∧
      result_rel (LIST_REL v_rel) v_rel r r'

def simD (s : flatSem.state κ φ) (ds : List flatLang.exp) : Prop :=
  ∀ ⦃s' r t⦄, flatSem.evaluate_decs s ds = (s',r) → state_rel s t → no_Mat_decs ds →
    r ≠ some (.Rabort .Rtype_error) →
    ∃ r' t', closSem.evaluate (compile_decs ds,[],t) = (r',t') ∧ state_rel s' t' ∧
      match r, r' with
      | none, .Rval _ => True
      | some e, .Rerr e' => exc_rel v_rel e e'
      | _, _ => False

variable {env : flatSem.environment flatSem.v} {s s' : flatSem.state κ φ} {es : List flatLang.exp}
  {e : flatLang.exp} {m : List (Option mlstring)} {db : List closSem.v} {t : closSem.state κ φ}

theorem sim_many {vs : List flatSem.v} (ih : sim env s es)
    (h : flatSem.evaluate env s es = (s',.Rval vs)) (hs : state_rel s t)
    (hr : env_rel env m db) (hm : EVERY no_Mat es) :
    ∃ ws t', closSem.evaluate (compile m es,db,t) = (.Rval ws,t') ∧ state_rel s' t' ∧ LIST_REL v_rel vs ws := by
  obtain ⟨r,t',he,hs',hr'⟩ := ih h hs hr hm (by simp)
  cases r <;> try contradiction
  exact ⟨_,_,he,hs',hr'⟩

theorem sim_one {vs : List flatSem.v} (ih : sim env s [e])
    (h : flatSem.evaluate env s [e] = (s',.Rval vs)) (hs : state_rel s t)
    (hr : env_rel env m db) (hm : no_Mat e) :
    ∃ x y t', vs = [x] ∧ closSem.evaluate (compile m [e],db,t) = (.Rval [y],t') ∧
      state_rel s' t' ∧ v_rel x y := by
  obtain ⟨x,rfl⟩ := flatProps.evaluate_sing _ _ _ _ _ h
  obtain ⟨ws,t',he,hs',hw⟩ := sim_many ih h hs hr ⟨hm,trivial⟩
  rcases ws with _|⟨y,_|ws⟩ <;> simp [LIST_REL] at hw
  exact ⟨x,y,t',rfl,he,hs',hw⟩

theorem sim_error {err : semanticPrimitives.error_result flatSem.v} (ih : sim env s es)
    (h : flatSem.evaluate env s es = (s',.Rerr err)) (hs : state_rel s t)
    (hr : env_rel env m db) (hm : EVERY no_Mat es) (hn : err ≠ .Rabort .Rtype_error) :
    ∃ err' t', closSem.evaluate (compile m es,db,t) = (.Rerr err',t') ∧ state_rel s' t' ∧
      exc_rel v_rel err err' := by
  obtain ⟨r,t',he,hs',hr'⟩ := ih h hs hr hm (by simp [hn])
  cases r <;> try contradiction
  exact ⟨_,_,he,hs',hr'⟩

theorem rev_rel {as : List flatSem.v} {bs : List closSem.v} (hr : LIST_REL v_rel as bs) :
    LIST_REL v_rel (REVERSE as) (REVERSE bs) := by
  induction as generalizing bs with
  | nil => cases bs <;> simp [LIST_REL,REVERSE] at hr ⊢
  | cons x as ih =>
    cases bs <;> simp [LIST_REL] at hr
    rename_i y ys
    simp only [REVERSE,List.reverse_cons]
    exact rel_append (ih hr.2) (show LIST_REL v_rel [x] [y] from ⟨hr.1,trivial⟩)

theorem extend_none {y : closSem.v} (hr : env_rel env m db) : env_rel env (none::m) (y::db) := by
  rw [env_rel_def] at hr ⊢
  intro n x h
  simpa [findi,EL,TL,Nat.add_comm 1] using hr n x h

theorem sim_lit (l : ast.lit) (tr : tra) : sim env s [.Lit tr l] := by
  intro m db r u t h hs hr hm hn
  rw [(flatSem.evaluate_def (κ := κ) (φ := φ)).2.2.1] at h
  cases h
  rw [compile]
  cases l
  all_goals
    refine ⟨.Rval [_],t,?_,hs,And.intro (by constructor) trivial⟩
    simp only [compile_lit]
    apply eval_op (vs := []) (by rw [closSem.evaluate]) (by simp) (by simp)
    first | rfl | simp [REVERSE,closSem.do_app,closSem.make_const]

theorem empty_env : env_rel ⟨[]⟩ [] [] := by
  rw [env_rel_def]
  simp [ALOOKUP]

theorem sim_decs_cons (s : flatSem.state κ φ) (d : flatLang.exp) (ds : List flatLang.exp)
    (ih : (∀ u r, flatSem.evaluate_dec s d = (u,r) ∧ r = none → simD u ds) ∧
      sim ⟨[]⟩ s [d]) : simD s (d::ds) := by
  intro u r t h hs hm hn
  rw [(flatSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2] at h
  rw [no_Mat_decs] at hm
  rw [compile_decs,closProps.evaluate_APPEND]
  generalize hf : flatSem.evaluate_dec s d = z at h
  obtain ⟨v,q⟩ := z
  have hf' := hf
  rw [(flatSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hf
  split at hf
  · rename_i v' vs hv
    split at hf
    · rename_i eq
      cases hf
      obtain ⟨x,y,t',_,he,hs',_⟩ := sim_one ih.2 hv hs empty_env hm.1
      rw [he]
      dsimp only
      obtain ⟨r',t'',he',hs'',hr'⟩ := ih.1 _ _ ⟨hf',rfl⟩ h hs' hm.2 hn
      rw [he']
      cases r <;> cases r' <;> exact ⟨_,_,rfl,hs'',hr'⟩
    · cases hf
      cases h
      contradiction
  · rename_i v' err hv
    cases hf
    cases h
    obtain ⟨err',t',he,hs',hr'⟩ := sim_error ih.2 hv hs empty_env ⟨hm.1,trivial⟩ (by simpa using hn)
    rw [he]
    exact ⟨_,_,rfl,hs',hr'⟩

theorem sim_con (tr : tra) (cn : Option (flatLang.ctor_id × flatLang.type_id))
    (ih : sim env s (REVERSE es)) : sim env s [.Con tr cn es] := by
  intro m db r u t h hs hr hm hn
  have good : EVERY no_Mat (REVERSE es) := by
    simp [EVERY,no_Mat] at hm
    simpa [every_iff,REVERSE] using hm

  rcases cn with _|⟨i,ty⟩
  · rw [(flatSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.1] at h
    rw [compile,early_evaluate_SmartCons]
    split at h
    · rename_i v vs hv
      cases h
      obtain ⟨ws,t',he,hs',hr'⟩ := sim_many ih hv hs hr good
      obtain ⟨len,rel⟩ := (LIST_REL_EL ..).mp (rev_rel hr')
      refine ⟨.Rval [.Block 0 (REVERSE ws)],t',?_,hs',And.intro (v_rel.conv_none len (by rwa [len])) trivial⟩
      apply eval_op he (by simp) (by simp)
      rfl
    · rename_i v err hv
      cases h
      obtain ⟨err',t',he,hs',hr'⟩ := sim_error ih hv hs hr good (by simpa using hn)
      rw [(closSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.2.2.1,he]
      exact ⟨_,_,rfl,hs',hr'⟩
    · simp
  · rw [(flatSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.2.1] at h
    rw [compile,early_evaluate_SmartCons]
    split at h
    · rename_i v vs hv
      cases h
      obtain ⟨ws,t',he,hs',hr'⟩ := sim_many ih hv hs hr good
      obtain ⟨len,rel⟩ := (LIST_REL_EL ..).mp (rev_rel hr')
      refine ⟨.Rval [.Block (encode_ctor_tag i ty) (REVERSE ws)],t',?_,hs',And.intro (v_rel.conv_some len (by rwa [len])) trivial⟩
      apply eval_op he (by simp) (by simp)
      rfl
    · rename_i v err hv
      cases h
      obtain ⟨err',t',he,hs',hr'⟩ := sim_error ih hv hs hr good (by simpa using hn)
      rw [(closSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.2.2.1,he]
      exact ⟨_,_,rfl,hs',hr'⟩


theorem sim_raise (tr : tra) (ih : sim env s [e]) : sim env s [.Raise tr e] := by
  intro m db r u t h hs hr hm hn
  rw [(flatSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.1] at h
  rw [compile,(closSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.1,HD_compile]
  simp only [EVERY,no_Mat,and_true] at hm
  split at h
  · rename_i v vs hv
    cases h
    obtain ⟨x,y,t',rfl,he,hs',hr'⟩ := sim_one ih hv hs hr hm
    rw [he]
    exact ⟨_,_,rfl,hs',hr'⟩
  · rename_i v err hv
    cases h
    obtain ⟨err',t',he,hs',hr'⟩ := sim_error ih hv hs hr ⟨hm,trivial⟩ (by simpa using hn)
    rw [he]
    exact ⟨_,_,rfl,hs',hr'⟩

theorem sim_tick (tr : tra) (ih : sim env s [e]) : sim env s [.Tick tr e] := by
  intro m db r u t h hs hr hm hn
  rw [(flatSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h
  rw [compile,(closSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.2.1,HD_compile]
  simp only [EVERY,no_Mat,and_true] at hm
  split at h
  · rename_i v vs hv
    obtain ⟨x,y,t',rfl,he,hs',hr'⟩ := sim_one ih hv hs hr hm
    obtain ⟨hc,hd⟩ := state_rel_dec_clock hs'
    rw [he]
    dsimp only
    rw [(closSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.2.2.2.2.2.2.1,← hc]
    split at h <;> rename_i h0 <;> cases h
    · rw [if_pos h0]; exact ⟨_,_,rfl,hs',rfl⟩
    · rw [if_neg h0,eval_var (by simp)]
      exact ⟨_,_,rfl,hd,And.intro hr' trivial⟩
  · rename_i v err hv
    cases h
    obtain ⟨err',t',he,hs',hr'⟩ := sim_error ih hv hs hr ⟨hm,trivial⟩ (by simpa using hn)
    rw [he]
    exact ⟨_,_,rfl,hs',hr'⟩

theorem sim_cons {f : flatLang.exp}
    (ih : (∀ s' r x, flatSem.evaluate env s [e] = (s',r) ∧ r = .Rval x → sim env s' (f::es)) ∧
      sim env s [e]) : sim env s (e::f::es) := by
  intro m db r u t h hs hr hm hn
  rw [(flatSem.evaluate_def (κ := κ) (φ := φ)).2.1] at h
  rw [compile,closProps.evaluate_APPEND]
  split at h
  · rename_i v vs hv
    obtain ⟨x,y,t',rfl,he,hs',hr'⟩ := sim_one ih.2 hv hs hr hm.1
    have tail := ih.1 _ _ _ ⟨hv,rfl⟩
    rw [he]
    dsimp only
    split at h
    · rename_i w ws hw
      cases h
      obtain ⟨zs,t'',he',hs'',hr''⟩ := sim_many tail hw hs' hr hm.2
      rw [he']
      exact ⟨_,_,rfl,hs'',And.intro hr' hr''⟩
    · rename_i w err hw
      cases h
      obtain ⟨err',t'',he',hs'',hr''⟩ := sim_error tail hw hs' hr hm.2 (by simpa using hn)
      rw [he']
      exact ⟨_,_,rfl,hs'',hr''⟩
  · rename_i v err hv
    cases h
    obtain ⟨err',t',he,hs',hr'⟩ := sim_error ih.2 hv hs hr ⟨hm.1,trivial⟩ (by simpa using hn)
    rw [he]
    exact ⟨_,_,rfl,hs',hr'⟩

theorem sim_let {f : flatLang.exp} (tr : tra) (n : Option ast.varN)
    (ih : (∀ s' r vs, flatSem.evaluate env s [e] = (s',r) ∧ r = .Rval vs →
       sim ⟨opt_bind n (HD vs) env.v⟩ s' [f]) ∧ sim env s [e]) :
    sim env s [.Let tr n e f] := by
  intro m db r u t h hs hr hm hn
  rw [(flatSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.2.2.2.2.2.2.2.1] at h
  rw [compile,(closSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.2.1]
  simp only [EVERY,no_Mat,and_true] at hm
  split at h
  · rename_i v vs hv
    obtain ⟨x,y,t',rfl,he,hs',hr'⟩ := sim_one ih.2 hv hs hr hm.1
    rw [he]
    dsimp only
    rw [HD_compile]
    have he' : env_rel ⟨opt_bind n (HD [x]) env.v⟩ (n::m) ([y]++db) := by
      cases n
      · exact extend_none hr
      · exact env_rel_CONS (env := env) (xs := env.v) ⟨hr,hr'⟩
    exact ih.1 _ _ _ ⟨hv,rfl⟩ h hs' he' ⟨hm.2,trivial⟩ hn
  · rename_i v err hv
    cases h
    obtain ⟨err',t',he,hs',hr'⟩ := sim_error ih.2 hv hs hr ⟨hm.1,trivial⟩ (by simpa using hn)
    rw [he]
    exact ⟨_,_,rfl,hs',hr'⟩


theorem sim_if (tr : tra) (a b : flatLang.exp)
    (ih : (∀ v r vs e', flatSem.evaluate env s [e] = (v,r) ∧ r = .Rval vs ∧
      flatSem.do_if (HD vs) a b = some e' → sim env v [e']) ∧ sim env s [e]) :
    sim env s [.If tr e a b] := by
  intro m db r u t h hs hr hm hn
  rw [(flatSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.2.2.2.2.2.1] at h
  rw [compile,(closSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.1,HD_compile]
  simp only [EVERY,no_Mat,and_true] at hm
  split at h
  · rename_i v vs hv
    obtain ⟨x,y,t',rfl,he,hs',hr'⟩ := sim_one ih.2 hv hs hr hm.1
    rw [he]
    dsimp only
    rw [show HD [y] = y from rfl]
    by_cases hx : x = flatSem.Boolv True
    · subst x
      rw [early_v_rel_Boolv] at hr'
      subst y
      have hif : flatSem.do_if (HD [flatSem.Boolv True]) a b = some a := by simp [HD,flatSem.do_if]
      rw [hif] at h
      rw [if_pos rfl,HD_compile]
      exact ih.1 _ _ _ _ ⟨hv,rfl,hif⟩ h hs' hr ⟨hm.2.1,trivial⟩ hn
    by_cases hy : x = flatSem.Boolv False
    · subst x
      rw [early_v_rel_Boolv] at hr'
      subst y
      have hif : flatSem.do_if (HD [flatSem.Boolv False]) a b = some b := by simp [HD,flatSem.do_if,hx]
      rw [hif] at h
      rw [if_neg (by simp [closSem.Boolv,true_tag,false_tag]),if_pos rfl,HD_compile]
      exact ih.1 _ _ _ _ ⟨hv,rfl,hif⟩ h hs' hr ⟨hm.2.2,trivial⟩ hn
    simp [flatSem.do_if,HD,hx,hy] at h
    exact False.elim (hn h.2.symm)
  · rename_i v err hv
    cases h
    obtain ⟨err',t',he,hs',hr'⟩ := sim_error ih.2 hv hs hr ⟨hm.1,trivial⟩ (by simpa using hn)
    rw [he]
    exact ⟨_,_,rfl,hs',hr'⟩

theorem sim_handle (tr : tra) (pes : List (flatLang.pat × flatLang.exp))
    (ih : (∀ v r err x z bs row p e', flatSem.evaluate env s [e] = (v,r) ∧ r = .Rerr err ∧
        err = .Rraise x ∧ flatSem.pmatch_rows pes v x = .Match z ∧ z = (bs,row) ∧ row = (p,e') ∧
        ALL_DISTINCT (flatLang.pat_bindings p) → sim ⟨bs ++ env.v⟩ v [e']) ∧ sim env s [e]) :
    sim env s [.Handle tr e pes] := by
  intro m db r u t h hs hr hm hn
  simp only [EVERY,and_true] at hm
  rcases pes with _|⟨⟨p,f⟩,_|ps⟩ <;> try solve | simp [no_Mat] at hm
  cases p <;> simp [no_Mat] at hm
  rename_i n
  obtain ⟨hm,hf⟩ := hm
  rw [(flatSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.2.1] at h
  simp only [compile,dest_pat]
  rw [(closSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.2.1,HD_compile]
  split at h
  · rename_i v vs hv
    cases h
    obtain ⟨ws,t',he,hs',hr'⟩ := sim_many ih.2 hv hs hr ⟨hm,trivial⟩
    rw [he]; exact ⟨_,_,rfl,hs',hr'⟩
  · rename_i v x hv
    obtain ⟨err',t',he,hs',hr'⟩ := sim_error ih.2 hv hs hr ⟨hm,trivial⟩ (by simp)
    cases err' <;> try contradiction
    rename_i y
    rw [he]
    dsimp only
    rw [HD_compile]
    have hp : flatSem.pmatch_rows [(.Pvar n,f)] v x = .Match ([(n,x)],.Pvar n,f) := by
      simp [flatSem.pmatch_rows,flatSem.pmatch]
    have hd : ALL_DISTINCT (flatLang.pat_bindings (.Pvar n)) := by simp [flatLang.pat_bindings,ALL_DISTINCT]
    simp only [hp,if_pos hd] at h
    exact ih.1 _ _ _ _ _ _ _ _ _ ⟨hv,rfl,rfl,hp,rfl,rfl,hd⟩ h hs'
      (env_rel_CONS (env := env) (xs := env.v) ⟨hr,hr'⟩) ⟨hf,trivial⟩ hn
  · rename_i v err hv
    cases h
    obtain ⟨err',t',he,hs',hr'⟩ := sim_error ih.2 hv hs hr ⟨hm,trivial⟩ (by simpa using hn)
    cases err' <;> try contradiction
    rw [he]; exact ⟨_,_,rfl,hs',hr'⟩


abbrev functions := List (ast.varN × ast.varN × flatLang.exp)

def rec_names (fs : functions) := MAP (fun p => some p.1) fs

noncomputable def rec_code (fs : functions) (m : List (Option mlstring)) :=
  MAP (fun p => ((1 : Nat),HD (compile (some p.2.1 :: (rec_names fs ++ m)) [p.2.2]))) fs

theorem rec_length (fs : functions) (m : List (Option mlstring)) :
    LENGTH (rec_code fs m) = LENGTH fs := by simp [rec_code,MAP,LENGTH]

theorem rec_env {fs : functions} (hr : env_rel env m db)
    (hd : ALL_DISTINCT (MAP Prod.fst fs)) (hm : EVERY no_Mat (MAP (Prod.snd ∘ Prod.snd) fs)) :
    env_rel ⟨flatSem.build_rec_env fs env env.v⟩ (rec_names fs ++ m)
      (GENLIST (closSem.Recclosure none [] db (rec_code fs m)) (LENGTH (rec_code fs m)) ++ db) := by
  let f := fun p : ast.varN × ast.varN × flatLang.exp => (p.1,flatSem.Recclosure env fs p.1)
  have eq : flatSem.build_rec_env fs env env.v = MAP f fs ++ env.v := by
    unfold flatSem.build_rec_env
    suffices ∀ l : functions, FOLDR (fun p acc => f p :: acc) env.v l = MAP f l ++ env.v from this fs
    intro l
    induction l <;> simp [FOLDR,MAP, *]
  rw [eq,rec_length]
  refine env_rel_APPEND (env1 := env) _ (MAP f fs) _ _ _ _ ⟨hr,?_,?_⟩
  · simp only [MAP,List.map_map]
    apply early_LIST_REL_MAP_GENLIST
    intro n hn
    exact v_rel.recclosure hn hr hd hm
  · simp [rec_names,MAP,Function.comp_def,f]

theorem sim_letrec (tr : ast.varN) (fs : functions)
    (ih : ALL_DISTINCT (MAP Prod.fst fs) → sim ⟨flatSem.build_rec_env fs env env.v⟩ s [e]) :
    sim env s [.Letrec tr fs e] := by
  intro m db r u t h hs hr hm hn
  rw [(flatSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h
  split at h
  · rename_i hd
    have good : EVERY no_Mat (MAP (Prod.snd ∘ Prod.snd) fs) := by
      simp only [EVERY,no_Mat,and_true] at hm
      rw [every_iff]
      intro a ha
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
      exact hm.1 _ hp
    have ok : EVERY (fun p => p.1 ≤ t.max_app ∧ p.1 ≠ 0) (rec_code fs m) := by
      rw [every_iff]
      intro a ha
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
      exact ⟨hs.1,by simp⟩
    rw [compile,(closSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.2.2.2.2.1]
    simp only [EVERY,no_Mat,and_true] at hm
    unfold rec_code rec_names MAP at ok
    rw [if_pos ok]
    dsimp only
    rw [HD_compile]
    exact ih hd h hs (rec_env hr hd good) ⟨hm.2,trivial⟩ hn
  · cases h; contradiction

theorem el_mem {α : Type} [Nonempty α] (xs : List α) (n : Nat) (h : n < LENGTH xs) : EL n xs ∈ xs := by
  induction xs generalizing n with
  | nil => simp at h
  | cons a xs ih =>
    cases n
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih _ (Nat.lt_of_succ_lt_succ h))

theorem el_map {α β : Type} [Nonempty α] [Nonempty β] (f : α → β) (xs : List α)
    (n : Nat) (h : n < LENGTH xs) : EL n (MAP f xs) = f (EL n xs) := by
  induction xs generalizing n with
  | nil => simp at h
  | cons a xs ih =>
    cases n
    · rfl
    · exact ih _ (Nat.lt_of_succ_lt_succ h)

theorem closure_match {f x : flatSem.v} {g y : closSem.v} {ma : Nat}
    (hf : v_rel f g) (hx : v_rel x y) (hm : 1 ≤ ma)
    (ha : flatSem.do_opapp [f,x] = some (env,e)) :
    ∃ m db, env_rel env m db ∧ no_Mat e ∧
      closSem.dest_closure ma none g [y] = some (.Full_app (HD (compile m [e])) db []) := by
  cases hf <;> try contradiction
  · rename_i en m db n body hr he
    simp [flatSem.do_opapp] at ha
    obtain ⟨rfl,rfl⟩ := ha
    refine ⟨some n::m,y::db,env_rel_CONS (env := en) (xs := en.v) ⟨hr,hx⟩,he,?_⟩
    simp [closSem.dest_closure,closSem.check_loc,hm,REVERSE,TAKE,DROP]
  · rename_i fs i en m db hi hr hd ht
    simp only [flatSem.do_opapp,if_pos hd,early_find_recfun_EL _ _ ⟨hi,hd⟩] at ha
    cases ha
    have hbody := (every_iff.mp ht) _ (List.mem_map_of_mem (f := Prod.snd ∘ Prod.snd) (el_mem fs i hi))
    refine ⟨some (EL i fs).2.1 :: (rec_names fs ++ m),
      y :: (GENLIST (closSem.Recclosure none [] db (rec_code fs m)) (LENGTH (rec_code fs m)) ++ db),
      env_rel_CONS (env := en) (xs := flatSem.build_rec_env fs en en.v) ⟨rec_env hr hd ht,hx⟩,hbody,?_⟩
    have he : EL i (rec_code fs m) =
        (1,HD (compile (some (EL i fs).2.1 :: (rec_names fs ++ m)) [(EL i fs).2.2])) :=
      el_map _ _ _ hi
    change closSem.dest_closure ma none (.Recclosure none [] db (rec_code fs m) i) [y] = _
    simp only [closSem.dest_closure,he,closSem.check_loc,rec_length]
    simp [Nat.not_le.mpr hi,hm,REVERSE,TAKE,DROP]


theorem apply_pair {x f : closLang.exp} {tr : tra} :
    closSem.evaluate ([closLang.App tr none f [x]],db,t) =
      match closSem.evaluate ([x,f],db,t) with
      | (.Rval [a,b],u) => closSem.evaluate_app none b [a] u
      | z => z := by
  rw [(closSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.2.2.2.2.2.1,if_pos (by simp),
    (closSem.evaluate_def (κ := κ) (φ := φ)).2.1]
  cases h : closSem.evaluate ([x],db,t) with
  | mk r u =>
    cases r with
    | Rerr => rfl
    | Rval vs =>
      obtain ⟨v,rfl⟩ := closProps.evaluate_SING h
      dsimp only
      cases h' : closSem.evaluate ([f],db,u) with
      | mk r w =>
        cases r with
        | Rerr => rfl
        | Rval ws =>
          obtain ⟨z,rfl⟩ := closProps.evaluate_SING h'
          rfl

theorem apply_full {g y : closSem.v} {body : closLang.exp} {db' : List closSem.v}
    (hd : closSem.dest_closure t.max_app none g [y] = some (.Full_app body db' [])) :
    closSem.evaluate_app none g [y] t =
    if t.clock = 0 then (.Rerr (.Rabort .Rtimeout_error),t)
    else closSem.evaluate ([body],db',closSem.dec_clock 1 t) := by
  rw [closProps.evaluate_app_rw _ _ _ _ (by simp),hd]
  dsimp only
  by_cases hc : t.clock = 0
  · rw [if_pos hc,if_pos (by simp [hc])]
    rw [← hc]
  · rw [if_neg hc,if_neg (by simp; omega)]
    change (match closSem.evaluate ([body],db',closSem.dec_clock 1 t) with
      | (.Rval [w],s1) => closSem.evaluate_app none w [] s1
      | z => z) = _
    cases h : closSem.evaluate ([body],db',closSem.dec_clock 1 t) with
    | mk r u =>
      cases r with
      | Rerr => rfl
      | Rval vs =>
        obtain ⟨v,rfl⟩ := closProps.evaluate_SING h
        simp [closSem.evaluate_app]

theorem eval_identity {tr : tra} :
    closSem.evaluate ([closLang.Let tr (compile m [e]) (.Var tr 0)],db,t) =
      closSem.evaluate (compile m [e],db,t) := by
  rw [(closSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.2.1]
  cases h : closSem.evaluate (compile m [e],db,t) with
  | mk r v =>
    cases r with
    | Rerr => rfl
    | Rval vs =>
      have len := closProps.evaluate_IMP_LENGTH h
      rw [LENGTH_compile] at len
      obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp len.symm
      dsimp only
      rw [eval_var (by simp)]
      rfl

theorem nop_cases {o : flatLang.op} {a : flatLang.exp} (hd : dest_nop o es = some a) :
    (∃ tr, o = .Src (.FromTo .IntT (.WordT .W8)) ∧ es = [.App tr (.Src (.FromTo .CharT .IntT)) [a]]) ∨
    (∃ tr, o = .Src (.FromTo .IntT .CharT) ∧ es = [.App tr (.Src (.FromTo (.WordT .W8) .IntT)) [a]]) := by
  unfold dest_nop at hd
  split at hd
  · split at hd <;> try contradiction
    split at hd <;> try contradiction
    cases hd
    exact .inl ⟨_,by assumption,by congr 3⟩
  · split at hd <;> try contradiction
    split at hd <;> try contradiction
    split at hd <;> try contradiction
    cases hd
    exact .inr ⟨_,by assumption,by congr 3⟩

theorem compile_plain {o : flatLang.op} {tr : tra} (h : dest_nop o es = none) :
    compile m [.App tr o es] = [compile_op tr o (compile m (REVERSE es))] := by
  rw [compile]
  split <;> grind

theorem compile_nop {o : flatLang.op} {tr : tra} {a : flatLang.exp} (h : dest_nop o es = some a) :
    compile m [.App tr o es] = compile m [a] := by
  rw [compile]
  split <;> grind

theorem nop_inner {o : flatLang.op} {a : flatLang.exp} (hd : dest_nop o es = some a) :
    closSem.evaluate (compile m (REVERSE es),db,t) = closSem.evaluate (compile m [a],db,t) := by
  rcases nop_cases hd with ⟨tr,rfl,rfl⟩|⟨tr,rfl,rfl⟩
  · simp only [REVERSE,List.reverse_singleton]
    rw [compile_plain (by simp [dest_nop])]
    exact eval_identity (tr := .None)
  · simp only [REVERSE,List.reverse_singleton]
    rw [compile_plain (by simp [dest_nop])]
    change closSem.evaluate ([arg1 (compile m [a]) (fun x => x)],db,t) = _
    generalize he : compile m [a] = xs
    have len := LENGTH_compile m [a]
    rw [he] at len
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp len
    rfl

theorem nop_valid {o : flatLang.op} {a : flatLang.exp} {vs : List flatSem.v}
    (hd : dest_nop o es = some a) (h : flatSem.evaluate env s (REVERSE es) = (s',.Rval vs)) :
    ∃ i, vs = [.Litv (.IntLit i)] ∧ 0 ≤ i ∧ i < 256 := by
  rcases nop_cases hd with ⟨tr,rfl,rfl⟩|⟨tr,rfl,rfl⟩
  all_goals
    simp only [REVERSE,List.reverse_singleton] at h
    rw [(flatSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.2.2.2.2.1] at h
    split at h <;> try solve | cases h
    rename_i u args hu
    simp only [REVERSE,List.reverse_singleton] at hu
    obtain ⟨x,rfl⟩ := flatProps.evaluate_sing _ _ _ _ _ hu
    simp only [REVERSE,List.reverse_singleton,reduceCtorEq,if_false,flatLang.op.Src.injEq] at h
    dsimp only [flatSem.do_app] at h
  · have ht : semanticPrimitives.check_type .CharT (flatSem.flat_to_v x) := by
      apply Classical.byContradiction
      intro hn; rw [if_neg hn] at h; cases h
    rw [if_pos ht] at h
    obtain ⟨c,rfl⟩ := early_check_type_CharT_flat_to_v ht
    dsimp only [semanticPrimitives.do_conversion,flatSem.v_to_flat,flatSem.flat_to_v,
      semanticPrimitives.the_Litv_Char,evaluate.list_result] at h
    cases h
    exact ⟨_,rfl,Int.natCast_nonneg _,by have : ORD c < 256 := c.val.isLt; omega⟩
  · have ht : semanticPrimitives.check_type (.WordT .W8) (flatSem.flat_to_v x) := by
      apply Classical.byContradiction
      intro hn; rw [if_neg hn] at h; cases h
    rw [if_pos ht] at h
    obtain ⟨c,rfl⟩ := early_check_type_WordT_W8_flat_to_v ht
    dsimp only [semanticPrimitives.do_conversion,flatSem.v_to_flat,flatSem.flat_to_v,
      semanticPrimitives.the_Litv_Word8,evaluate.list_result] at h
    cases h
    exact ⟨_,rfl,Int.natCast_nonneg _,by have := w2n_lt_256 c; omega⟩


theorem sim_nop {o : flatLang.op} {a : flatLang.exp} {tr : tra}
    (hd : dest_nop o es = some a) (ih : sim env s (REVERSE es)) : sim env s [.App tr o es] := by
  intro m db r u t h hs hr hm hn
  have good : EVERY no_Mat (REVERSE es) := by
    simp [EVERY,no_Mat] at hm
    simpa [every_iff,REVERSE] using hm
  rw [compile_nop hd,← nop_inner hd]
  rw [(flatSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.2.2.2.2.1] at h
  split at h
  · rename_i v vs hv
    obtain ⟨i,rfl,h0,h1⟩ := nop_valid hd hv
    obtain ⟨ws,t',he,hs',hr'⟩ := sim_many ih hv hs hr good
    rcases ws with _|⟨y,_|ws⟩ <;> simp [LIST_REL] at hr'
    cases hr'
    have num := num_cast h0
    rcases nop_cases hd with ⟨tr',rfl,rfl⟩|⟨tr',rfl,rfl⟩
    · simp only [REVERSE,List.reverse_singleton,reduceCtorEq,if_false,flatLang.op.Src.injEq] at h
      dsimp only [flatSem.do_app] at h
      simp [semanticPrimitives.check_type,flatSem.flat_to_v,
        semanticPrimitives.do_conversion,semanticPrimitives.the_Litv_IntLit,flatSem.v_to_flat,evaluate.list_result] at h
      obtain ⟨rfl,rfl⟩ := h
      refine ⟨_,_,he,hs',And.intro ?_ trivial⟩
      have eq : Int.ofNat (w2n (i2w i : word8)) = i := by
        change (w2n (i2w i : word8) : Int) = _
        rw [word_mod,int_mod,if_neg (by decide),Int.fmod_eq_emod_of_nonneg _ (by decide),Int.emod_eq_of_lt h0 h1]
      simpa only [eq] using (v_rel.lit_word8 (b := i2w i))
    · simp only [REVERSE,List.reverse_singleton,reduceCtorEq,if_false,flatLang.op.Src.injEq] at h
      dsimp only [flatSem.do_app] at h
      simp [semanticPrimitives.check_type,flatSem.flat_to_v,
        semanticPrimitives.do_conversion,semanticPrimitives.the_Litv_IntLit,flatSem.v_to_flat,evaluate.list_result,
        show ¬i < 0 by omega,show ¬i > 255 by omega] at h
      obtain ⟨rfl,rfl⟩ := h
      refine ⟨_,_,he,hs',And.intro ?_ trivial⟩
      have eq : Int.ofNat (ORD (CHR (Num (ABS i)))) = i := by
        rw [ABS,if_neg (by omega),Aux.ORD_CHR _ (by omega)]
        exact num
      simpa only [eq] using (v_rel.lit_char (c := CHR (Num (ABS i))))
  · rename_i v err hv
    cases h
    exact ih hv hs hr good hn

theorem args_error {xs : List closLang.exp} {tr : tra} {o : flatLang.op}
    {err : semanticPrimitives.error_result closSem.v} {t' : closSem.state κ φ}
    (he : closSem.evaluate (xs,db,t) = (.Rerr err,t')) :
    closSem.evaluate ([compile_op tr o xs],db,t) = (.Rerr err,t') := by
  by_cases ha : o = .Src .Opapp
  · subst o
    simp only [compile_op,arg2]
    split
    · rw [apply_pair,he]
    · rw [(closSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.2.1,he]
  by_cases hb : o = .Src .Eval
  · subst o; simp only [compile_op]
    rw [(closSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.2.2.1,he]
  by_cases hc : o = .Src (.ThunkOp .ForceThunk)
  · subst o; simp only [compile_op]
    rw [(closSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.2.2.1,he]
  exact early_compile_op_evaluates_args ⟨he,ha,hb,hc⟩


theorem install_tail {ds : List flatLang.exp} (ih : simD s ds)
    {r : Option (semanticPrimitives.error_result flatSem.v)}
    (h : flatSem.evaluate_decs s ds = (s',r)) (hs : state_rel s t) (hm : no_Mat_decs ds)
    (hn : r ≠ some (.Rabort .Rtype_error)) :
    ∃ res t', closSem.evaluate (compile_decs ds ++ compile [] [.Con .None none []],[],t) = (res,t') ∧
      state_rel s' t' ∧ result_rel (LIST_REL v_rel) v_rel
        (match r with | none => .Rval [flatSem.Unitv] | some err => .Rerr err)
        (match res with | .Rval vs => .Rval [LAST vs] | .Rerr err => .Rerr err) := by
  have last (ws : List closSem.v) : LAST (ws ++ [closSem.Unit]) = closSem.Unit := by
    induction ws with
    | nil => rfl
    | cons w ws ih => cases ws <;> exact ih
  obtain ⟨z,t',he,hs',hr⟩ := ih h hs hm hn
  rw [closProps.evaluate_APPEND,he]
  cases r <;> cases z <;> try contradiction
  · rename_i vs
    have hu : closSem.evaluate (compile [] [.Con .None none []],[],t') = (.Rval [closSem.Unit],t') := by
      simp [compile,SmartCons,NULL]
      apply eval_op (vs := []) (by rw [closSem.evaluate]) (by simp) (by simp)
      rfl
    dsimp only
    rw [hu]
    refine ⟨_,_,rfl,hs',And.intro ?_ trivial⟩
    rw [last]
    exact early_v_rel_Unitv.mpr rfl
  · exact ⟨_,_,rfl,hs',hr⟩

theorem thunk_match {vs : List flatSem.v} {ws : List closSem.v} {mode : ast.thunk_mode} {x : flatSem.v}
    (hs : state_rel s t) (hr : LIST_REL v_rel vs ws) (hd : flatSem.dest_thunk vs s.refs = .IsThunk mode x) :
    ∃ b ptr y, vs = [.Loc b ptr] ∧ ws = [.RefPtr b ptr] ∧
      closSem.dest_thunk ws t.refs = .IsThunk mode y ∧ v_rel x y := by
  rcases vs with _|⟨a,vs⟩ <;> try contradiction
  cases a <;> try contradiction
  cases vs <;> try contradiction
  rename_i b ptr
  rcases ws with _|⟨y,_|ws⟩ <;> simp [LIST_REL] at hr
  cases hr
  cases eq : semanticPrimitives.store_lookup ptr s.refs with
  | none => simp [flatSem.dest_thunk,eq] at hd
  | some z =>
    cases z <;> simp [flatSem.dest_thunk,eq] at hd
    rename_i m w
    obtain ⟨y,hy,hw⟩ := lookup_thunk ⟨hs,eq⟩
    cases m <;> by_cases hb : b <;> simp [hb] at hd
    all_goals
      obtain ⟨rfl,rfl⟩ := hd
      exact ⟨_,_,_,rfl,rfl,by simp [closSem.dest_thunk,hy,hb],hw⟩

theorem force_code :
    compile [some (mlstring.mlit "f")] [flatSem.AppUnit (.Var_local .None (mlstring.mlit "f"))] =
    [closSem.AppUnit (.Var .None 0)] := by
  unfold flatSem.AppUnit
  rw [compile_plain (by simp [dest_nop])]
  simp [compile_op,REVERSE,compile,findi,SmartCons,NULL,arg2,closSem.AppUnit]

set_option maxHeartbeats 1000000 in
theorem sim_app (tr : tra) (o : flatLang.op)
    (ih : (∀ s' r vs x env' e,
        flatSem.evaluate env s (REVERSE es) = (s',r) ∧ r = .Rval vs ∧ o = .Src .Opapp ∧
        flatSem.do_opapp (REVERSE vs) = some x ∧ x = (env',e) ∧ s'.clock ≠ 0 →
        sim env' (flatSem.dec_clock s') [e]) ∧
      (∀ s' r vs x decs v3 ec retv s'',
        flatSem.evaluate env s (REVERSE es) = (s',r) ∧ r = .Rval vs ∧ o ≠ .Src .Opapp ∧
        o = .Src .Eval ∧ flatSem.do_eval (REVERSE vs) s'.eval_config = some x ∧ x = (decs,v3) ∧
        v3 = (ec,retv) ∧
        s'' = {s' with eval_config := ec, ptr_eq_oracle := shift_seq 1 s'.ptr_eq_oracle} ∧
        s''.clock ≠ 0 → simD (flatSem.dec_clock s'') decs) ∧
      (∀ s' r vs mode x,
        flatSem.evaluate env s (REVERSE es) = (s',r) ∧ r = .Rval vs ∧ o ≠ .Src .Opapp ∧
        o ≠ .Src .Eval ∧ o = .Src (.ThunkOp .ForceThunk) ∧ flatSem.dest_thunk vs s'.refs = .IsThunk mode x ∧
        mode = .NotEvaluated →
        sim ⟨[(mlstring.mlit "f",x)]⟩ s' [flatSem.AppUnit (.Var_local .None (mlstring.mlit "f"))]) ∧
      sim env s (REVERSE es)) :
    sim env s [.App tr o es] := by
  cases hd : dest_nop o es with
  | some a => exact sim_nop hd ih.2.2.2
  | none =>
    intro m db r u t h hs hr hm hn
    have good : EVERY no_Mat (REVERSE es) := by
      simp [EVERY,no_Mat] at hm
      simpa [every_iff,REVERSE] using hm
    obtain ⟨app,install,force,args⟩ := ih
    rw [compile_plain hd]
    rw [(flatSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.2.2.2.2.1] at h
    split at h
    case h_2 =>
      rename_i v err hv
      cases h
      obtain ⟨err',t',he,hs',hr'⟩ := sim_error args hv hs hr good (by simpa using hn)
      exact ⟨_,_,args_error he,hs',hr'⟩
    rename_i v vs hv
    obtain ⟨ws,t',he,hs',hw⟩ := sim_many args hv hs hr good
    have hl := flatProps.evaluate_length _ _ _ _ _ hv
    split at h
    · rename_i hop
      subst o
      split at h
      · cases h; contradiction
      rename_i env' body ha
      have rev := rev_rel hw
      generalize heq : REVERSE vs = vals at rev ha
      generalize heq' : REVERSE ws = vals' at rev
      have shape : ∃ f x, vals = [f,x] := by
        rcases vals with _|⟨f,vals⟩ <;> try contradiction
        cases f <;> try contradiction
        all_goals rcases vals with _|⟨x,_|vals⟩ <;> try contradiction
        all_goals exact ⟨_,_,rfl⟩
      obtain ⟨f,x,rfl⟩ := shape
      rcases vals' with _|⟨g,_|⟨y,_|vals'⟩⟩ <;> simp [LIST_REL] at rev
      obtain ⟨m',db',hr',hm',hc⟩ := closure_match rev.1 rev.2 hs'.1 ha
      have hws := congrArg List.reverse heq'
      simp [REVERSE] at hws
      subst ws
      generalize hx : compile m (REVERSE es) = xs at he ⊢
      have len := closProps.evaluate_IMP_LENGTH he
      rcases xs with _|⟨ex,_|⟨ef,_|xs⟩⟩ <;> simp at len
      rw [compile_op,arg2,apply_pair,he]
      dsimp only
      rw [apply_full hc,← hs'.2.2.1]
      split at h
      · rename_i hz
        cases h
        rw [if_pos hz]
        exact ⟨_,_,rfl,hs',rfl⟩
      · rename_i hz
        rw [if_neg hz,HD_compile]
        rw [← heq] at ha
        exact app _ _ _ _ _ _ ⟨hv,rfl,rfl,ha,rfl,hz⟩ h (state_rel_dec_clock hs').2 hr' ⟨hm',trivial⟩ hn
    rename_i notApp

    split at h
    · subst o
      split at h
      · cases h; contradiction
      rename_i ds ec retv hdo
      obtain ⟨ds',exps,cfg,target,rel,eq,hinstall,hmat,_,hexps⟩ :=
        early_do_eval_install ⟨hdo,hs',rev_rel hw⟩
      cases eq
      simp only [compile_op]
      rw [(closSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.2.2.1,he]
      dsimp only
      rw [if_pos rfl,hinstall,← rel.2.2.1]
      dsimp only at h
      split at h
      · rename_i hz
        cases h
        rw [if_pos hz]
        exact ⟨_,_,rfl,rel,rfl⟩
      · rename_i hz
        rw [if_neg hz,hexps (by rw [← rel.2.2.1]; exact hz)]
        have ihd := install _ _ _ _ _ _ _ _ _ ⟨hv,rfl,notApp,rfl,hdo,rfl,rfl,rfl,hz⟩
        split at h
        · rename_i u' hd'
          cases h
          obtain ⟨z,t'',he2,hs2,hr2⟩ := install_tail ihd hd' (state_rel_dec_clock rel).2 hmat (by simp)
          dsimp only
          rw [he2]
          cases z <;> exact ⟨_,_,rfl,hs2,hr2⟩
        · rename_i u' err hd'
          cases h
          obtain ⟨z,t'',he2,hs2,hr2⟩ := install_tail ihd hd' (state_rel_dec_clock rel).2 hmat (by simpa using hn)
          dsimp only
          rw [he2]
          cases z <;> exact ⟨_,_,rfl,hs2,hr2⟩
    rename_i notEval
    split at h
    · subst o
      simp only [compile_op]
      rw [(closSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.2.2.1,he]
      dsimp only
      rw [if_neg (by simp),if_pos rfl]
      split at h
      · cases h; contradiction
      · cases h; contradiction
      · rename_i x hx
        obtain ⟨b,ptr,y,rfl,rfl,hd',rel⟩ := thunk_match hs' hw hx
        cases h
        rw [hd']
        exact ⟨_,_,rfl,hs',And.intro rel trivial⟩
      · rename_i x hx
        obtain ⟨b,ptr,y,rfl,rfl,hd',rel⟩ := thunk_match hs' hw hx
        rw [hd']
        have ihf := force _ _ _ _ _ ⟨hv,rfl,notApp,notEval,rfl,hx,rfl⟩
        have her := env_rel_CONS (env := (⟨[]⟩ : flatSem.environment flatSem.v))
          (n := mlstring.mlit "f") (xs := []) ⟨empty_env,rel⟩
        have hmf : EVERY no_Mat [flatSem.AppUnit (.Var_local .None (mlstring.mlit "f"))] := by
          simp [EVERY,flatSem.AppUnit,no_Mat]
        dsimp only
        split at h
        · rename_i v' vs2 hv'
          obtain ⟨ys,t'',he2,hs2,hr2⟩ := sim_many ihf hv' hs' her hmf
          rw [force_code] at he2
          rw [he2]
          split at h
          · cases h; contradiction
          rename_i refs hu
          cases h
          obtain ⟨refs',hu',hs3⟩ := early_rel_update_thunk ⟨hs2,hr2⟩ hu
          dsimp only
          rw [hu']
          exact ⟨_,_,rfl,hs3,hr2⟩
        · rename_i v' err hv'
          cases h
          obtain ⟨err',t'',he2,hs2,hr2⟩ := sim_error ihf hv' hs' her hmf (by simpa using hn)
          rw [force_code] at he2
          rw [he2]
          exact ⟨_,_,rfl,hs2,hr2⟩
    rename_i notForce
    split at h
    · cases h; contradiction
    rename_i u' res hdo
    cases h
    exact early_compile_op_correct ⟨hdo,hs',he,rev_rel hw,by rw [LENGTH_compile, ← hl]; simp [REVERSE],notApp,notForce⟩

theorem simulation (κ φ : Type) :
    (∀ env (s : flatSem.state κ φ) es, sim env s es) ∧
    (∀ (s : flatSem.state κ φ) ds, simD s ds) := by
  have ind := flatSem.evaluate_ind (κ := κ) (φ := φ) sim (fun s e => sim ⟨[]⟩ s [e]) simD
  refine (fun h => ⟨(ind h).1,(ind h).2.2⟩) ?_
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro env s m db r u t h hs hr hm hn
    rw [(flatSem.evaluate_def (κ := κ) (φ := φ)).1] at h
    cases h
    rw [compile,closSem.evaluate]
    exact ⟨_,_,rfl,hs,trivial⟩
  · exact fun _ _ _ _ _ ih => sim_cons ih
  · exact fun _ _ tr l => sim_lit l tr
  · exact fun _ _ tr _ ih => sim_raise tr ih
  · exact fun _ _ tr _ pes ih => sim_handle tr pes ih
  · exact fun _ _ tr _ ih => sim_con tr none ih
  · exact fun _ _ tr cn _ ih => sim_con tr (some cn) ih
  · intro env s tr n m db r u t h hs hr hm hn
    rw [(flatSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.2.2.1] at h
    split at h
    · cases h; contradiction
    rename_i x hx
    cases h
    obtain ⟨hl,hr'⟩ := env_rel_def.mp hr n x hx
    rw [compile]
    exact ⟨_,_,eval_var hl,hs,And.intro hr' trivial⟩
  · intro env s tr n e m db r u t h hs hr hm hn
    rw [(flatSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.2.2.2.1] at h
    cases h
    rw [compile,(closSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.2.2.2.1,if_pos ⟨hs.1,by decide⟩]
    exact ⟨_,_,rfl,hs,And.intro (v_rel.closure hr (by simpa [EVERY,no_Mat] using hm)) trivial⟩
  · exact fun _ _ tr o _ ih => sim_app tr o ih
  · exact fun _ _ tr _ a b ih => sim_if tr a b ih
  · intro env s tr e pes ih m db r u t h hs hr hm hn
    simp [EVERY,no_Mat] at hm
  · exact fun _ _ tr n _ _ ih => sim_let tr n ih
  · exact fun _ _ tr fs _ ih => sim_letrec tr fs ih
  · exact fun _ _ tr _ ih => sim_tick tr ih
  · exact fun _ _ ih => ih
  · intro s u r t h hs hm hn
    rw [(flatSem.evaluate_def (κ := κ) (φ := φ)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h
    cases h
    rw [compile_decs,closSem.evaluate]
    exact ⟨_,_,rfl,hs,trivial⟩
  · exact sim_decs_cons
end
end Aux.M9PartC

namespace flat_to_closProof
open HOL misc backend_common flat_to_clos
open mlstring (mlstring explode)
open flatLang (encode_ctor_tag)
open flatProps (no_Mat no_Mat_decs)
open backendProps (pure_co pure_cc)
open clos_interp (clos_interpreter)
open Aux.M9PartC

/- HOL4: (∀env ^s es m db res1 s1 t.
     evaluate env s es = (s1,res1) ∧ state_rel s t ∧ env_rel env m db ∧
     EVERY no_Mat es ∧ res1 ≠ Rerr (Rabort Rtype_error) ⇒
     ∃res2 t1.
       evaluate (compile m es,db,t) = (res2,t1) ∧ state_rel s1 t1 ∧
       result_rel (LIST_REL v_rel) v_rel res1 res2) ∧
  ∀^s ds res1 s1 t.
    evaluate_decs s ds = (s1,res1) ∧ state_rel s t ∧ no_Mat_decs ds ∧
    res1 ≠ SOME (Rabort Rtype_error) ⇒
    ∃res2 t1.
      evaluate (compile_decs ds,[],t) = (res2,t1) ∧ state_rel s1 t1 ∧
      ∃v. (let
             res1' = case res1 of NONE => Rval v | SOME e => Rerr e
           in
             result_rel (LIST_REL (λx y. T)) v_rel res1' res2)

`s` has type `('c, 'ffi) flatSem$state`. The elements of the list `v` have a general type, here `α`. -/
theorem compile_correct {α κ φ : Type} [Nonempty α] :
    (∀ (env : flatSem.environment flatSem.v) (s : flatSem.state κ φ) (es : List flatLang.exp)
        (m : List (Option mlstring)) (db : List closSem.v)
        (res1 : semanticPrimitives.result (List flatSem.v) flatSem.v) (s1 : flatSem.state κ φ)
        (t : closSem.state κ φ),
      flatSem.evaluate env s es = (s1, res1) ∧ state_rel s t ∧ env_rel env m db ∧
        EVERY no_Mat es ∧ res1 ≠ .Rerr (.Rabort .Rtype_error) →
      ∃ res2 t1,
        closSem.evaluate (compile m es, db, t) = (res2, t1) ∧ state_rel s1 t1 ∧
        semanticPrimitivesProps.result_rel (LIST_REL v_rel) v_rel res1 res2) ∧
    (∀ (s : flatSem.state κ φ) (ds : List flatLang.exp)
        (res1 : Option (semanticPrimitives.error_result flatSem.v)) (s1 : flatSem.state κ φ)
        (t : closSem.state κ φ),
      flatSem.evaluate_decs s ds = (s1, res1) ∧ state_rel s t ∧ no_Mat_decs ds ∧
        res1 ≠ some (.Rabort .Rtype_error) →
      ∃ res2 t1,
        closSem.evaluate (compile_decs ds, [], t) = (res2, t1) ∧ state_rel s1 t1 ∧
        ∃ v : List α,
          let res1' : semanticPrimitives.result (List α) flatSem.v :=
            match res1 with
            | none => .Rval v
            | some e => .Rerr e
          semanticPrimitivesProps.result_rel (LIST_REL (fun _ _ => True)) v_rel res1' res2) := by
  obtain ⟨expressions,declarations⟩ := simulation κ φ
  constructor
  · rintro env s es m db r s' t ⟨he,hs,hr,hm,hn⟩
    exact expressions env s es he hs hr hm hn
  · rintro s ds r s' t ⟨he,hs,hm,hn⟩
    obtain ⟨z,t',he',hs',hr'⟩ := declarations s ds he hs hm hn
    refine ⟨_,_,he',hs',?_⟩
    cases r <;> cases z <;> try contradiction
    · rename_i ws
      have many (ys : List closSem.v) : ∃ xs : List α, LIST_REL (fun _ _ => True) xs ys := by
        induction ys with
        | nil => exact ⟨[],trivial⟩
        | cons y ys ih =>
          obtain ⟨xs,hxs⟩ := ih
          exact ⟨Classical.ofNonempty :: xs,And.intro trivial hxs⟩
      exact many ws
    · exact ⟨[],hr'⟩

/- HOL4: (case pes of [(Pvar _, _)] => T | _ => F) ==>
  ?nm rhs. dest_pat pes = SOME (nm, rhs) -/
theorem dest_pat_from_case {α : Type} {pes : List (flatLang.pat × α)} :
    (match pes with
      | [(.Pvar _, _)] => True
      | _ => False) →
    ∃ nm rhs, dest_pat pes = some (nm, rhs) := by
  split
  · exact fun _ => ⟨_,_,rfl⟩
  · simp

/- HOL4: !funs f1 f2 R.
    (!n. n < LENGTH funs ==> R (f1 (EL n funs)) (f2 n)) ==>
    LIST_REL R (MAP f1 funs) (GENLIST f2 (LENGTH funs)) -/
theorem LIST_REL_MAP_GENLIST {α β γ : Type} [Nonempty α] :
    ∀ (funs : List α) (f1 : α → β) (f2 : Nat → γ) (R : β → γ → Prop),
      (∀ n, n < LENGTH funs → R (f1 (EL n funs)) (f2 n)) →
      LIST_REL R (MAP f1 funs) (GENLIST f2 (LENGTH funs)) := by
  exact early_LIST_REL_MAP_GENLIST

/- HOL4: dest_Constant x = SOME c ⇔
    (∃t. x = Op t (BlockOp (Constant c)) []) ∨
    (∃t i. x = Op t (IntOp (Const i)) [] ∧ c = ConstInt i) ∨
    (∃t n. x = Op t (BlockOp (Cons n)) [] ∧ c = ConstCons n []) -/
theorem dest_Constant_IMP {x : closLang.exp} {c : closLang.const} :
    dest_Constant x = some c ↔
      (∃ t, x = .Op t (.BlockOp (.Constant c)) []) ∨
      (∃ t i, x = .Op t (.IntOp (.Const i)) [] ∧ c = .ConstInt i) ∨
      (∃ t n, x = .Op t (.BlockOp (.Cons n)) [] ∧ c = .ConstCons n []) := by
  exact early_dest_Constant_IMP

/- HOL4: ∀xs ys.
    dest_Constants xs = SOME ys ⇒
    LIST_REL (λx y. dest_Constant x = SOME y) xs ys -/
theorem dest_Constants_IMP :
    ∀ (xs : List closLang.exp) (ys : List closLang.const),
      dest_Constants xs = some ys → LIST_REL (fun x y => dest_Constant x = some y) xs ys := by
  intro xs
  induction xs with
  | nil => rintro ys h; simp [dest_Constants] at h; subst ys; trivial
  | cons x xs ih =>
    intro ys h
    rw [dest_Constants] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    cases h
    rw [LIST_REL]
    exact ⟨by assumption,ih _ (by assumption)⟩

/- HOL4: dest_Constant x = SOME c ⇒
  evaluate ([x],db,s) = (Rval [make_const c], s) -/
theorem dest_Constant_evaluate {κ φ : Type} {x : closLang.exp} {c : closLang.const}
    {db : List closSem.v} {s : closSem.state κ φ} :
    dest_Constant x = some c →
    closSem.evaluate ([x], db, s) = (.Rval [closSem.make_const c], s) := by
  exact early_dest_Constant_evaluate

/- HOL4: ∀xs x.
    dest_Constants xs = SOME x ⇒
    evaluate (xs,db,s) = (Rval (MAP make_const x), s) -/
theorem dest_Constants_evaluate {κ φ : Type} {db : List closSem.v} {s : closSem.state κ φ} :
    ∀ (xs : List closLang.exp) (x : List closLang.const),
      dest_Constants xs = some x →
      closSem.evaluate (xs, db, s) = (.Rval (MAP closSem.make_const x), s) := by
  exact early_dest_Constants_evaluate

/- HOL4: evaluate ([SmartCons t tag xs],db,s) = evaluate ([Op t (BlockOp (Cons tag)) xs],db,s) -/
theorem evaluate_SmartCons {κ φ : Type} {t : backend_common.tra} {tag : Nat}
    {xs : List closLang.exp} {db : List closSem.v} {s : closSem.state κ φ} :
    closSem.evaluate ([SmartCons t tag xs], db, s) =
      closSem.evaluate ([closLang.exp.Op t (.BlockOp (.Cons tag)) xs], db, s) := by
  exact early_evaluate_SmartCons

/- HOL4: !l0 n.
    n < LENGTH l0 /\ ALL_DISTINCT (MAP FST l0) ==>
    find_recfun (FST (EL n l0)) l0 = SOME (SND (EL n l0)) -/
theorem find_recfun_EL {α β : Type} [Nonempty α] [Nonempty β] :
    ∀ (l0 : List (mlstring × α × β)) (n : Nat),
      n < LENGTH l0 ∧ ALL_DISTINCT (MAP Prod.fst l0) →
      semanticPrimitives.find_recfun (EL n l0).1 l0 = some (EL n l0).2 := by
  exact early_find_recfun_EL

/- HOL4: z = (x,y) ==> x = FST z /\ y = SND z -/
theorem IMP_PAIR {α β : Type} {z : α × β} {x : α} {y : β} :
    z = (x, y) → x = z.1 ∧ y = z.2 := by rintro rfl; exact ⟨rfl,rfl⟩

/- HOL4: state_rel s1 t1 ==>
  (LEAST ptr. ptr ∉ FDOM t1.refs) = LENGTH s1.refs -/
theorem state_rel_LEAST {κ φ : Type} {s1 : flatSem.state κ φ} {t1 : closSem.state κ φ} :
    state_rel s1 t1 → LEAST (fun ptr => ¬ IN ptr (FDOM t1.refs)) = LENGTH s1.refs := by
  exact early_state_rel_LEAST

/- HOL4: evaluate (es,env,s) = (Rerr err,s') ==>
  evaluate ([Let t es e],env,s) = (Rerr err,s') -/
theorem evaluate_Let_error {κ φ : Type} {es : List closLang.exp} {env : List closSem.v}
    {s s' : closSem.state κ φ} {err : semanticPrimitives.error_result closSem.v}
    {t : backend_common.tra} {e : closLang.exp} :
    closSem.evaluate (es, env, s) = (.Rerr err, s') →
    closSem.evaluate ([closLang.exp.Let t es e], env, s) = (.Rerr err, s') := by
  exact early_evaluate_Let_error

/- HOL4: evaluate (es,env,s) = (Rerr err,s') ==>
  evaluate ([Op t op es],env,s) = (Rerr err,s') -/
theorem evaluate_Op_error {κ φ : Type} {es : List closLang.exp} {env : List closSem.v}
    {s s' : closSem.state κ φ} {err : semanticPrimitives.error_result closSem.v}
    {t : backend_common.tra} {op : closLang.op} :
    closSem.evaluate (es, env, s) = (.Rerr err, s') →
    closSem.evaluate ([closLang.exp.Op t op es], env, s) = (.Rerr err, s') := by
  exact early_evaluate_Op_error

/- HOL4: y ≠ 0 ⇒
  x quot y = (if x % y ≠ 0 ∧ (if x < 0 then 0 ≤ y else y < 0)
              then x / y + 1 else x / y) ∧
  x rem y = (if x % y ≠ 0 ∧ (if x < 0 then 0 ≤ y else y < 0)
             then x % y - y else x % y) -/
theorem int_quot_rem_by_div_mod {x y : Int} :
    y ≠ 0 →
    int_quot x y =
      (if int_mod x y ≠ 0 ∧ (if x < 0 then 0 ≤ y else y < 0) then int_div x y + 1
       else int_div x y) ∧
    int_rem x y =
      (if int_mod x y ≠ 0 ∧ (if x < 0 then 0 ≤ y else y < 0) then int_mod x y - y
       else int_mod x y) := by exact quot_rem

/- HOL4: evaluate (xs,db,t) = (Rval ws,t1) ∧ 2 ≤ LENGTH ws ∧ k = LENGTH ws - 2 ∧
  EL k ws = Number y ∧ EL (k + 1) ws = Number x ⇒
  evaluate ([compile_trunc_div tt is_div k xs],db,t) =
    if y = 0 then (Rerr (Rraise (Block (backend_common$runtime_exn_tag div_tag) [])),t1)
    else (Rval [Number (if is_div then x quot y else x rem y)],t1) -/
theorem evaluate_compile_trunc_div {κ φ : Type} {xs : List closLang.exp} {db ws : List closSem.v}
    {t t1 : closSem.state κ φ} {k : Nat} {x y : Int} {tt : backend_common.tra} {is_div : Prop} :
    closSem.evaluate (xs, db, t) = (.Rval ws, t1) ∧ 2 ≤ LENGTH ws ∧ k = LENGTH ws - 2 ∧
      EL k ws = .Number y ∧ EL (k + 1) ws = .Number x →
    closSem.evaluate ([compile_trunc_div tt is_div k xs], db, t) =
      if y = 0 then (.Rerr (.Rraise (.Block (runtime_exn_tag div_tag) [])), t1)
      else (.Rval [.Number (if is_div then int_quot x y else int_rem x y)], t1) := by
  exact early_evaluate_compile_trunc_div

/- HOL4: evaluate (xs,db,t) = (Rerr err,t1) /\
  op <> Src Opapp /\ op <> Src Eval /\ op <> Src (ThunkOp ForceThunk)
  ==>
  evaluate ([compile_op tra op xs],db,t) = (Rerr err,t1) -/
theorem compile_op_evaluates_args {κ φ : Type} {xs : List closLang.exp} {db : List closSem.v}
    {t t1 : closSem.state κ φ} {err : semanticPrimitives.error_result closSem.v}
    {op : flatLang.op} {tra : backend_common.tra} :
    closSem.evaluate (xs, db, t) = (.Rerr err, t1) ∧ op ≠ .Src .Opapp ∧ op ≠ .Src .Eval ∧
      op ≠ .Src (.ThunkOp .ForceThunk) →
    closSem.evaluate ([compile_op tra op xs], db, t) = (.Rerr err, t1) := by
  exact early_compile_op_evaluates_args

/- HOL4: v_rel (Boolv b) v = (v = Boolv b) -/
theorem v_rel_Boolv {b : Prop} {v : closSem.v} :
    v_rel (flatSem.Boolv b) v ↔ v = closSem.Boolv b := by
  exact early_v_rel_Boolv

/- HOL4: v_rel Unitv v = (v = Block 0 []) -/
theorem v_rel_Unitv {v : closSem.v} : v_rel flatSem.Unitv v ↔ v = .Block 0 [] := by
  exact early_v_rel_Unitv

/-! In the statements below, `^op_goal` is the HOL4 term
  do_app s1 op vs = SOME (s2,res2) /\
  state_rel s1 (t1:('c,'ffi) closSem$state) /\
  evaluate (xs,db,t) = (Rval ws,t1) /\
  LIST_REL v_rel vs (REVERSE ws) /\
  LENGTH xs = LENGTH vs /\ op <> Src Opapp /\ op <> Src (ThunkOp ForceThunk) ==>
  ∃res2' t1.
    evaluate ([compile_op tt op xs],db,t) = (res2',t1) ∧
    state_rel s2 t1 ∧
    result_rel (LIST_REL v_rel) v_rel (evaluate$list_result res2) res2' -/

/- HOL4: (op = Src Opref) \/
  (?n. op = El n) \/
  (op = Src Opassign) ==>
  ^op_goal -/
theorem op_refs {κ φ : Type} {op : flatLang.op} {s1 s2 : flatSem.state κ φ} {vs : List flatSem.v}
    {res2 : semanticPrimitives.result flatSem.v flatSem.v} {t t1 : closSem.state κ φ}
    {xs : List closLang.exp} {db ws : List closSem.v} {tt : backend_common.tra} :
    op = .Src .Opref ∨ (∃ n, op = .El n) ∨ op = .Src .Opassign →
    flatSem.do_app s1 op vs = some (s2, res2) ∧ state_rel s1 t1 ∧
      closSem.evaluate (xs, db, t) = (.Rval ws, t1) ∧ LIST_REL v_rel vs (REVERSE ws) ∧
      LENGTH xs = LENGTH vs ∧ op ≠ .Src .Opapp ∧ op ≠ .Src (.ThunkOp .ForceThunk) →
    ∃ res2' t1, closSem.evaluate ([compile_op tt op xs], db, t) = (res2', t1) ∧ state_rel s2 t1 ∧
      semanticPrimitivesProps.result_rel (LIST_REL v_rel) v_rel (evaluate.list_result res2) res2' := by
  exact early_op_refs

/- HOL4: op = Src Aw8length \/
  op = Src Aw8alloc \/
  op = Src Aw8sub_unsafe \/
  op = Src Aw8sub \/
  op = Src Aw8update_unsafe \/
  op = Src Aw8update ==>
  ^op_goal -/
theorem op_byte_arrays {κ φ : Type} {op : flatLang.op} {s1 s2 : flatSem.state κ φ}
    {vs : List flatSem.v} {res2 : semanticPrimitives.result flatSem.v flatSem.v}
    {t t1 : closSem.state κ φ} {xs : List closLang.exp} {db ws : List closSem.v}
    {tt : backend_common.tra} :
    op = .Src .Aw8length ∨ op = .Src .Aw8alloc ∨ op = .Src .Aw8sub_unsafe ∨ op = .Src .Aw8sub ∨
      op = .Src .Aw8update_unsafe ∨ op = .Src .Aw8update →
    flatSem.do_app s1 op vs = some (s2, res2) ∧ state_rel s1 t1 ∧
      closSem.evaluate (xs, db, t) = (.Rval ws, t1) ∧ LIST_REL v_rel vs (REVERSE ws) ∧
      LENGTH xs = LENGTH vs ∧ op ≠ .Src .Opapp ∧ op ≠ .Src (.ThunkOp .ForceThunk) →
    ∃ res2' t1, closSem.evaluate ([compile_op tt op xs], db, t) = (res2', t1) ∧ state_rel s2 t1 ∧
      semanticPrimitivesProps.result_rel (LIST_REL v_rel) v_rel (evaluate.list_result res2) res2' := by
  exact early_op_byte_arrays

/- HOL4: op = Src Aw8subBit_unsafe \/
  op = Src Aw8updateBit_unsafe ==>
  ^op_goal -/
theorem op_byte_bits {κ φ : Type} {op : flatLang.op} {s1 s2 : flatSem.state κ φ}
    {vs : List flatSem.v} {res2 : semanticPrimitives.result flatSem.v flatSem.v}
    {t t1 : closSem.state κ φ} {xs : List closLang.exp} {db ws : List closSem.v}
    {tt : backend_common.tra} :
    op = .Src .Aw8subBit_unsafe ∨ op = .Src .Aw8updateBit_unsafe →
    flatSem.do_app s1 op vs = some (s2, res2) ∧ state_rel s1 t1 ∧
      closSem.evaluate (xs, db, t) = (.Rval ws, t1) ∧ LIST_REL v_rel vs (REVERSE ws) ∧
      LENGTH xs = LENGTH vs ∧ op ≠ .Src .Opapp ∧ op ≠ .Src (.ThunkOp .ForceThunk) →
    ∃ res2' t1, closSem.evaluate ([compile_op tt op xs], db, t) = (res2', t1) ∧ state_rel s2 t1 ∧
      semanticPrimitivesProps.result_rel (LIST_REL v_rel) v_rel (evaluate.list_result res2) res2' := by
  exact early_op_byte_bits

/- HOL4: op = Src Aw8subBit \/ op = Src Aw8updateBit ==>
  ^op_goal -/
theorem op_byte_bits_safe {κ φ : Type} {op : flatLang.op} {s1 s2 : flatSem.state κ φ}
    {vs : List flatSem.v} {res2 : semanticPrimitives.result flatSem.v flatSem.v}
    {t t1 : closSem.state κ φ} {xs : List closLang.exp} {db ws : List closSem.v}
    {tt : backend_common.tra} :
    op = .Src .Aw8subBit ∨ op = .Src .Aw8updateBit →
    flatSem.do_app s1 op vs = some (s2, res2) ∧ state_rel s1 t1 ∧
      closSem.evaluate (xs, db, t) = (.Rval ws, t1) ∧ LIST_REL v_rel vs (REVERSE ws) ∧
      LENGTH xs = LENGTH vs ∧ op ≠ .Src .Opapp ∧ op ≠ .Src (.ThunkOp .ForceThunk) →
    ∃ res2' t1, closSem.evaluate ([compile_op tt op xs], db, t) = (res2', t1) ∧ state_rel s2 t1 ∧
      semanticPrimitivesProps.result_rel (LIST_REL v_rel) v_rel (evaluate.list_result res2) res2' := by
  exact early_op_byte_bits_safe

/- HOL4: do_app (if source_array then MemOp Length else BlockOp LengthBlock)
    [source] s = Rval (Number source_length,s) ==>
  evaluate ([CopyWord_checked trace source_array T],
    Number len::Number off::source::env,s) =
  if off < 0 \/ len < 0 \/ source_length < off + len then
    (Rerr (Rraise (Block (backend_common$runtime_exn_tag subscript_tag) [])),s)
  else
    evaluate ([Op trace (MemOp (CopyWord T))
      [Var trace 0; Var trace 1; Var trace 2]],
      Number len::Number off::source::env,s) -/
theorem evaluate_CopyWord_checked_new {κ φ : Type} {source_array : Prop} {source : closSem.v}
    {s : closSem.state κ φ} {source_length len off : Int} {trace : backend_common.tra}
    {env : List closSem.v} :
    closSem.do_app (if source_array then .MemOp .Length else .BlockOp .LengthBlock) [source] s =
      .Rval (.Number source_length, s) →
    closSem.evaluate ([CopyWord_checked trace source_array True],
        .Number len :: .Number off :: source :: env, s) =
      if off < 0 ∨ len < 0 ∨ source_length < off + len then
        (.Rerr (.Rraise (.Block (runtime_exn_tag subscript_tag) [])), s)
      else
        closSem.evaluate ([closLang.exp.Op trace (.MemOp (.CopyWord True))
            [.Var trace 0, .Var trace 1, .Var trace 2]],
          .Number len :: .Number off :: source :: env, s) := by
  exact early_evaluate_CopyWord_checked_new

/- HOL4: do_app (if source_array then MemOp Length else BlockOp LengthBlock)
    [source] s = Rval (Number source_length,s) /\
  FLOOKUP s.refs destination = SOME (ValueArray destination_values) ==>
  evaluate ([CopyWord_checked trace source_array F],
    Number dstoff::RefPtr destination_flag destination::
      Number len::Number off::source::env,s) =
  if off < 0 \/ len < 0 \/ source_length < off + len \/
     dstoff < 0 \/ &(LENGTH destination_values) < dstoff + len then
    (Rerr (Rraise (Block (backend_common$runtime_exn_tag subscript_tag) [])),s)
  else
    evaluate ([Op trace (MemOp (CopyWord F))
      [Var trace 0; Var trace 1; Var trace 2; Var trace 3; Var trace 4]],
      Number dstoff::RefPtr destination_flag destination::
        Number len::Number off::source::env,s) -/
theorem evaluate_CopyWord_checked_write {κ φ : Type} {source_array : Prop} {source : closSem.v}
    {s : closSem.state κ φ} {source_length dstoff len off : Int} {destination : Nat}
    {destination_values : List closSem.v} {destination_flag : Prop} {trace : backend_common.tra}
    {env : List closSem.v} :
    closSem.do_app (if source_array then .MemOp .Length else .BlockOp .LengthBlock) [source] s =
        .Rval (.Number source_length, s) ∧
      FLOOKUP s.refs destination = some (.ValueArray destination_values) →
    closSem.evaluate ([CopyWord_checked trace source_array False],
        .Number dstoff :: .RefPtr destination_flag destination ::
          .Number len :: .Number off :: source :: env, s) =
      if off < 0 ∨ len < 0 ∨ source_length < off + len ∨
          dstoff < 0 ∨ Int.ofNat (LENGTH destination_values) < dstoff + len then
        (.Rerr (.Rraise (.Block (runtime_exn_tag subscript_tag) [])), s)
      else
        closSem.evaluate ([closLang.exp.Op trace (.MemOp (.CopyWord False))
            [.Var trace 0, .Var trace 1, .Var trace 2, .Var trace 3, .Var trace 4]],
          .Number dstoff :: .RefPtr destination_flag destination ::
            .Number len :: .Number off :: source :: env, s) := by
  exact early_evaluate_CopyWord_checked_write

/- HOL4: state_rel s t /\ pointer < LENGTH s.refs /\
  LIST_REL v_rel values target_values ==>
  state_rel
    (s with refs := LUPDATE (Varray values) pointer s.refs)
    (t with refs := t.refs |+ (pointer,ValueArray target_values)) -/
theorem state_rel_value_array_update {κ φ : Type} {s : flatSem.state κ φ} {t : closSem.state κ φ}
    {pointer : Nat} {values : List flatSem.v} {target_values : List closSem.v} :
    state_rel s t ∧ pointer < LENGTH s.refs ∧ LIST_REL v_rel values target_values →
    state_rel { s with refs := LUPDATE (.Varray values) pointer s.refs }
      { t with refs := FUPDATE t.refs (pointer, .ValueArray target_values) } := by
  exact early_state_rel_value_array_update

/- HOL4: op = Src CopyVecVec \/ op = Src CopyVecArr \/
  op = Src CopyArrVec \/ op = Src CopyArrArr ==>
  ^op_goal -/
theorem op_word_copy {κ φ : Type} {op : flatLang.op} {s1 s2 : flatSem.state κ φ}
    {vs : List flatSem.v} {res2 : semanticPrimitives.result flatSem.v flatSem.v}
    {t t1 : closSem.state κ φ} {xs : List closLang.exp} {db ws : List closSem.v}
    {tt : backend_common.tra} :
    op = .Src .CopyVecVec ∨ op = .Src .CopyVecArr ∨ op = .Src .CopyArrVec ∨
      op = .Src .CopyArrArr →
    flatSem.do_app s1 op vs = some (s2, res2) ∧ state_rel s1 t1 ∧
      closSem.evaluate (xs, db, t) = (.Rval ws, t1) ∧ LIST_REL v_rel vs (REVERSE ws) ∧
      LENGTH xs = LENGTH vs ∧ op ≠ .Src .Opapp ∧ op ≠ .Src (.ThunkOp .ForceThunk) →
    ∃ res2' t1, closSem.evaluate ([compile_op tt op xs], db, t) = (res2', t1) ∧ state_rel s2 t1 ∧
      semanticPrimitivesProps.result_rel (LIST_REL v_rel) v_rel (evaluate.list_result res2) res2' := by
  exact early_op_word_copy

/- HOL4: 0 ≤ a ∧ a ≤ &l ∧ 0 ≤ b ∧ b ≤ &l ⇒
  backendProps$bounded_smallnum_app (SOME (32 * l)) SmallAdd a b =
  SOME (INL (a + b)) -/
theorem bounded_smallnum_add_offsets {a b : Int} {l : Nat} :
    0 ≤ a ∧ a ≤ Int.ofNat l ∧ 0 ≤ b ∧ b ≤ Int.ofNat l →
    backendProps.bounded_smallnum_app (some (32 * l)) .SmallAdd a b = some (.inl (a + b)) := by
  intro h
  change 0 ≤ a ∧ a ≤ (l : Int) ∧ 0 ≤ b ∧ b ≤ (l : Int) at h
  simp [backendProps.bounded_smallnum_app,backendProps.smallnum_app,semanticPrimitives.index_in_bounds]
  (repeat' split) <;> first | rfl | omega

/- HOL4: (if 0 ≤ len ∧ len ≤ l then
     if 0 ≤ off ∧ off ≤ l then if off + len ≤ l then x else y else y
   else y) =
  (if len < 0 then y else if off < 0 then y else
   if 0 ≤ off + len ∧ off + len ≤ l then x else (y:'a))

The numbers are integers: HOL4 prefers `int` for the overloaded operators in this theory. -/
theorem if_offsets_in_bounds {α : Type} {len off l : Int} {x y : α} :
    (if 0 ≤ len ∧ len ≤ l then
        if 0 ≤ off ∧ off ≤ l then if off + len ≤ l then x else y else y
      else y) =
    (if len < 0 then y else if off < 0 then y else
      if 0 ≤ off + len ∧ off + len ≤ l then x else y) := by (repeat' split) <;> first | rfl | omega

/- HOL4: op = Src CopyStrAw8 \/
  op = Src CopyAw8Str \/
  op = Src CopyAw8Aw8 \/
  op = Src CopyStrStr \/
  op = Src XorAw8Str_unsafe ==>
  ^op_goal -/
theorem op_byte_copy {κ φ : Type} {op : flatLang.op} {s1 s2 : flatSem.state κ φ}
    {vs : List flatSem.v} {res2 : semanticPrimitives.result flatSem.v flatSem.v}
    {t t1 : closSem.state κ φ} {xs : List closLang.exp} {db ws : List closSem.v}
    {tt : backend_common.tra} :
    op = .Src .CopyStrAw8 ∨ op = .Src .CopyAw8Str ∨ op = .Src .CopyAw8Aw8 ∨
      op = .Src .CopyStrStr ∨ op = .Src .XorAw8Str_unsafe →
    flatSem.do_app s1 op vs = some (s2, res2) ∧ state_rel s1 t1 ∧
      closSem.evaluate (xs, db, t) = (.Rval ws, t1) ∧ LIST_REL v_rel vs (REVERSE ws) ∧
      LENGTH xs = LENGTH vs ∧ op ≠ .Src .Opapp ∧ op ≠ .Src (.ThunkOp .ForceThunk) →
    ∃ res2' t1, closSem.evaluate ([compile_op tt op xs], db, t) = (res2', t1) ∧ state_rel s2 t1 ∧
      semanticPrimitivesProps.result_rel (LIST_REL v_rel) v_rel (evaluate.list_result res2) res2' := by
  exact early_op_byte_copy

/- HOL4: (!v1 v2 x1 x2 n.
    v_rel v1 x1 /\ v_rel v2 x2 /\ do_cmp v1 v2 = Cmp_val n ==>
    do_cmp x1 x2 = Cmp_val n) /\
  (!v1 v2 x1 x2 n.
    LIST_REL v_rel v1 x1 /\ LIST_REL v_rel v2 x2 /\
    do_cmp_list v1 v2 = Cmp_val n ==>
    do_cmp_list x1 x2 = Cmp_val n) -/
theorem do_cmp_v_rel :
    (∀ (v1 v2 : flatSem.v) (x1 x2 : closSem.v) (n : Int),
      v_rel v1 x1 ∧ v_rel v2 x2 ∧ flatSem.do_cmp v1 v2 = .Cmp_val n →
      closSem.do_cmp x1 x2 = .Cmp_val n) ∧
    (∀ (v1 v2 : List flatSem.v) (x1 x2 : List closSem.v) (n : Int),
      LIST_REL v_rel v1 x1 ∧ LIST_REL v_rel v2 x2 ∧ flatSem.do_cmp_list v1 v2 = .Cmp_val n →
      closSem.do_cmp_list x1 x2 = .Cmp_val n) := by
  exact early_do_cmp_v_rel

/- HOL4: op = Src PtrEq \/
  op = Src ConfigGC \/
  op = Src Equality \/
  op = Src PolyCompare ==>
  ^op_goal -/
theorem op_eq_gc {κ φ : Type} {op : flatLang.op} {s1 s2 : flatSem.state κ φ}
    {vs : List flatSem.v} {res2 : semanticPrimitives.result flatSem.v flatSem.v}
    {t t1 : closSem.state κ φ} {xs : List closLang.exp} {db ws : List closSem.v}
    {tt : backend_common.tra} :
    op = .Src .PtrEq ∨ op = .Src .ConfigGC ∨ op = .Src .Equality ∨ op = .Src .PolyCompare →
    flatSem.do_app s1 op vs = some (s2, res2) ∧ state_rel s1 t1 ∧
      closSem.evaluate (xs, db, t) = (.Rval ws, t1) ∧ LIST_REL v_rel vs (REVERSE ws) ∧
      LENGTH xs = LENGTH vs ∧ op ≠ .Src .Opapp ∧ op ≠ .Src (.ThunkOp .ForceThunk) →
    ∃ res2' t1, closSem.evaluate ([compile_op tt op xs], db, t) = (res2', t1) ∧ state_rel s2 t1 ∧
      semanticPrimitivesProps.result_rel (LIST_REL v_rel) v_rel (evaluate.list_result res2) res2' := by
  exact early_op_eq_gc

/- HOL4: !x ls y.
    v_to_char_list x = SOME ls /\ v_rel x y ==>
    v_to_list y = SOME (MAP (Number ∘ $&) (MAP ORD ls)) -/
theorem v_rel_v_to_char_list :
    ∀ (x : flatSem.v) (ls : string) (y : closSem.v),
      flatSem.v_to_char_list x = some ls ∧ v_rel x y →
      closSem.v_to_list y = some (MAP (closSem.v.Number ∘ int_of_num) (MAP ORD ls)) := by
  exact early_v_rel_v_to_char_list

/- HOL4: op = Src Explode \/
  op = Src Implode \/
  op = Src Strlen \/
  op = Src Strsub \/
  op = Src Strcat ==>
  ^op_goal -/
theorem op_str {κ φ : Type} {op : flatLang.op} {s1 s2 : flatSem.state κ φ}
    {vs : List flatSem.v} {res2 : semanticPrimitives.result flatSem.v flatSem.v}
    {t t1 : closSem.state κ φ} {xs : List closLang.exp} {db ws : List closSem.v}
    {tt : backend_common.tra} :
    op = .Src .Explode ∨ op = .Src .Implode ∨ op = .Src .Strlen ∨ op = .Src .Strsub ∨
      op = .Src .Strcat →
    flatSem.do_app s1 op vs = some (s2, res2) ∧ state_rel s1 t1 ∧
      closSem.evaluate (xs, db, t) = (.Rval ws, t1) ∧ LIST_REL v_rel vs (REVERSE ws) ∧
      LENGTH xs = LENGTH vs ∧ op ≠ .Src .Opapp ∧ op ≠ .Src (.ThunkOp .ForceThunk) →
    ∃ res2' t1, closSem.evaluate ([compile_op tt op xs], db, t) = (res2', t1) ∧ state_rel s2 t1 ∧
      semanticPrimitivesProps.result_rel (LIST_REL v_rel) v_rel (evaluate.list_result res2) res2' := by
  exact early_op_str

/- HOL4: op = Src Strsub_unsafe ==>
  ^op_goal -/
theorem op_str_unsafe {κ φ : Type} {op : flatLang.op} {s1 s2 : flatSem.state κ φ}
    {vs : List flatSem.v} {res2 : semanticPrimitives.result flatSem.v flatSem.v}
    {t t1 : closSem.state κ φ} {xs : List closLang.exp} {db ws : List closSem.v}
    {tt : backend_common.tra} :
    op = .Src .Strsub_unsafe →
    flatSem.do_app s1 op vs = some (s2, res2) ∧ state_rel s1 t1 ∧
      closSem.evaluate (xs, db, t) = (.Rval ws, t1) ∧ LIST_REL v_rel vs (REVERSE ws) ∧
      LENGTH xs = LENGTH vs ∧ op ≠ .Src .Opapp ∧ op ≠ .Src (.ThunkOp .ForceThunk) →
    ∃ res2' t1, closSem.evaluate ([compile_op tt op xs], db, t) = (res2', t1) ∧ state_rel s2 t1 ∧
      semanticPrimitivesProps.result_rel (LIST_REL v_rel) v_rel (evaluate.list_result res2) res2' := by
  exact early_op_str_unsafe

/- HOL4: (?n. op = GlobalVarLookup n) \/
  (?n. op = GlobalVarInit n) \/
  (?n. op = GlobalVarAlloc n) ==>
  ^op_goal -/
theorem op_globals {κ φ : Type} {op : flatLang.op} {s1 s2 : flatSem.state κ φ}
    {vs : List flatSem.v} {res2 : semanticPrimitives.result flatSem.v flatSem.v}
    {t t1 : closSem.state κ φ} {xs : List closLang.exp} {db ws : List closSem.v}
    {tt : backend_common.tra} :
    (∃ n, op = .GlobalVarLookup n) ∨ (∃ n, op = .GlobalVarInit n) ∨
      (∃ n, op = .GlobalVarAlloc n) →
    flatSem.do_app s1 op vs = some (s2, res2) ∧ state_rel s1 t1 ∧
      closSem.evaluate (xs, db, t) = (.Rval ws, t1) ∧ LIST_REL v_rel vs (REVERSE ws) ∧
      LENGTH xs = LENGTH vs ∧ op ≠ .Src .Opapp ∧ op ≠ .Src (.ThunkOp .ForceThunk) →
    ∃ res2' t1, closSem.evaluate ([compile_op tt op xs], db, t) = (res2', t1) ∧ state_rel s2 t1 ∧
      semanticPrimitivesProps.result_rel (LIST_REL v_rel) v_rel (evaluate.list_result res2) res2' := by
  exact early_op_globals

/- HOL4: op = Src Vlength \/
  op = Src Vsub \/
  op = Src Vsub_unsafe \/
  op = Src VfromList ==>
  ^op_goal -/
theorem op_vectors {κ φ : Type} {op : flatLang.op} {s1 s2 : flatSem.state κ φ}
    {vs : List flatSem.v} {res2 : semanticPrimitives.result flatSem.v flatSem.v}
    {t t1 : closSem.state κ φ} {xs : List closLang.exp} {db ws : List closSem.v}
    {tt : backend_common.tra} :
    op = .Src .Vlength ∨ op = .Src .Vsub ∨ op = .Src .Vsub_unsafe ∨ op = .Src .VfromList →
    flatSem.do_app s1 op vs = some (s2, res2) ∧ state_rel s1 t1 ∧
      closSem.evaluate (xs, db, t) = (.Rval ws, t1) ∧ LIST_REL v_rel vs (REVERSE ws) ∧
      LENGTH xs = LENGTH vs ∧ op ≠ .Src .Opapp ∧ op ≠ .Src (.ThunkOp .ForceThunk) →
    ∃ res2' t1, closSem.evaluate ([compile_op tt op xs], db, t) = (res2', t1) ∧ state_rel s2 t1 ∧
      semanticPrimitivesProps.result_rel (LIST_REL v_rel) v_rel (evaluate.list_result res2) res2' := by
  exact early_op_vectors

/- HOL4: op = Src Aalloc \/
  op = Src AallocFixed \/
  op = Src Asub_unsafe \/
  op = Src Asub \/
  op = Src Alength \/
  op = Src Aupdate_unsafe \/
  op = Src Aupdate ==>
  ^op_goal -/
theorem op_arrays {κ φ : Type} {op : flatLang.op} {s1 s2 : flatSem.state κ φ}
    {vs : List flatSem.v} {res2 : semanticPrimitives.result flatSem.v flatSem.v}
    {t t1 : closSem.state κ φ} {xs : List closLang.exp} {db ws : List closSem.v}
    {tt : backend_common.tra} :
    op = .Src .Aalloc ∨ op = .Src .AallocFixed ∨ op = .Src .Asub_unsafe ∨ op = .Src .Asub ∨
      op = .Src .Alength ∨ op = .Src .Aupdate_unsafe ∨ op = .Src .Aupdate →
    flatSem.do_app s1 op vs = some (s2, res2) ∧ state_rel s1 t1 ∧
      closSem.evaluate (xs, db, t) = (.Rval ws, t1) ∧ LIST_REL v_rel vs (REVERSE ws) ∧
      LENGTH xs = LENGTH vs ∧ op ≠ .Src .Opapp ∧ op ≠ .Src (.ThunkOp .ForceThunk) →
    ∃ res2' t1, closSem.evaluate ([compile_op tt op xs], db, t) = (res2', t1) ∧ state_rel s2 t1 ∧
      semanticPrimitivesProps.result_rel (LIST_REL v_rel) v_rel (evaluate.list_result res2) res2' := by
  exact early_op_arrays

/- HOL4: (?n0 n1. op = TagLenEq n0 n1) \/
  (?l. op = LenEq l) \/
  op = Src ListAppend ==>
  ^op_goal -/
theorem op_blocks {κ φ : Type} {op : flatLang.op} {s1 s2 : flatSem.state κ φ}
    {vs : List flatSem.v} {res2 : semanticPrimitives.result flatSem.v flatSem.v}
    {t t1 : closSem.state κ φ} {xs : List closLang.exp} {db ws : List closSem.v}
    {tt : backend_common.tra} :
    (∃ n0 n1, op = .TagLenEq n0 n1) ∨ (∃ l, op = .LenEq l) ∨ op = .Src .ListAppend →
    flatSem.do_app s1 op vs = some (s2, res2) ∧ state_rel s1 t1 ∧
      closSem.evaluate (xs, db, t) = (.Rval ws, t1) ∧ LIST_REL v_rel vs (REVERSE ws) ∧
      LENGTH xs = LENGTH vs ∧ op ≠ .Src .Opapp ∧ op ≠ .Src (.ThunkOp .ForceThunk) →
    ∃ res2' t1, closSem.evaluate ([compile_op tt op xs], db, t) = (res2', t1) ∧ state_rel s2 t1 ∧
      semanticPrimitivesProps.result_rel (LIST_REL v_rel) v_rel (evaluate.list_result res2) res2' := by
  exact early_op_blocks

/- HOL4: ∀s s'. (MAP (n2w ∘ ORD) s = MAP (n2w ∘ ORD) s' :word8 list) ⇔ s = s' -/
theorem MAP_n2w_ORD_eq :
    ∀ s s' : string,
      (MAP (n2w ∘ ORD) s : List word8) = MAP (n2w ∘ ORD) s' ↔ s = s' := by
  exact early_MAP_n2w_ORD_eq

/- HOL4: ∀cmp. int_cmp cmp (&m) (&n) ⇔ num_cmp cmp m n -/
theorem imp_cmp_eq_num_cmp {m n : Nat} :
    ∀ cmp : ast.opb,
      semanticPrimitives.int_cmp cmp (Int.ofNat m) (Int.ofNat n) ↔
        semanticPrimitives.num_cmp cmp m n := by
  exact early_imp_cmp_eq_num_cmp

/- HOL4: check_type IntT (flat_to_v (v:flatSem$v)) ==> ?i. v = Litv (IntLit i) -/
theorem check_type_IntT_flat_to_v {v : flatSem.v} :
    semanticPrimitives.check_type .IntT (flatSem.flat_to_v v) → ∃ i, v = .Litv (.IntLit i) := by
  exact early_check_type_IntT_flat_to_v

/- HOL4: check_type Float64T (flat_to_v (v:flatSem$v)) ==> ?w. v = Litv (Float64 w) -/
theorem check_type_Float64T_flat_to_v {v : flatSem.v} :
    semanticPrimitives.check_type .Float64T (flatSem.flat_to_v v) →
    ∃ w, v = .Litv (.Float64 w) := by
  exact early_check_type_Float64T_flat_to_v

/- HOL4: check_type (WordT W8) (flat_to_v (v:flatSem$v)) ==> ?w. v = Litv (Word8 w) -/
theorem check_type_WordT_W8_flat_to_v {v : flatSem.v} :
    semanticPrimitives.check_type (.WordT .W8) (flatSem.flat_to_v v) →
    ∃ w, v = .Litv (.Word8 w) := by
  exact early_check_type_WordT_W8_flat_to_v

/- HOL4: check_type (WordT W64) (flat_to_v (v:flatSem$v)) ==> ?w. v = Litv (Word64 w) -/
theorem check_type_WordT_W64_flat_to_v {v : flatSem.v} :
    semanticPrimitives.check_type (.WordT .W64) (flatSem.flat_to_v v) →
    ∃ w, v = .Litv (.Word64 w) := by
  exact early_check_type_WordT_W64_flat_to_v

/- HOL4: check_type CharT (flat_to_v (v:flatSem$v)) ==> ?c. v = Litv (Char c) -/
theorem check_type_CharT_flat_to_v {v : flatSem.v} :
    semanticPrimitives.check_type .CharT (flatSem.flat_to_v v) → ∃ c, v = .Litv (.Char c) := by
  exact early_check_type_CharT_flat_to_v

/- HOL4: check_type BoolT (flat_to_v (v:flatSem$v)) ==> v = Boolv F ∨ v = Boolv T -/
theorem check_type_BoolT_flat_to_v {v : flatSem.v} :
    semanticPrimitives.check_type .BoolT (flatSem.flat_to_v v) →
    v = flatSem.Boolv False ∨ v = flatSem.Boolv True := by
  exact early_check_type_BoolT_flat_to_v

/- HOL4: (∃a ty. op = Src (Arith a ty)) ==>
  ^op_goal -/
theorem op_arith {κ φ : Type} {op : flatLang.op} {s1 s2 : flatSem.state κ φ}
    {vs : List flatSem.v} {res2 : semanticPrimitives.result flatSem.v flatSem.v}
    {t t1 : closSem.state κ φ} {xs : List closLang.exp} {db ws : List closSem.v}
    {tt : backend_common.tra} :
    (∃ a ty, op = .Src (.Arith a ty)) →
    flatSem.do_app s1 op vs = some (s2, res2) ∧ state_rel s1 t1 ∧
      closSem.evaluate (xs, db, t) = (.Rval ws, t1) ∧ LIST_REL v_rel vs (REVERSE ws) ∧
      LENGTH xs = LENGTH vs ∧ op ≠ .Src .Opapp ∧ op ≠ .Src (.ThunkOp .ForceThunk) →
    ∃ res2' t1, closSem.evaluate ([compile_op tt op xs], db, t) = (res2', t1) ∧ state_rel s2 t1 ∧
      semanticPrimitivesProps.result_rel (LIST_REL v_rel) v_rel (evaluate.list_result res2) res2' := by
  exact early_op_arith

/- HOL4: (∃ty1 ty2. op = Src (FromTo ty1 ty2)) ==>
  ^op_goal -/
theorem op_from_to {κ φ : Type} {op : flatLang.op} {s1 s2 : flatSem.state κ φ}
    {vs : List flatSem.v} {res2 : semanticPrimitives.result flatSem.v flatSem.v}
    {t t1 : closSem.state κ φ} {xs : List closLang.exp} {db ws : List closSem.v}
    {tt : backend_common.tra} :
    (∃ ty1 ty2, op = .Src (.FromTo ty1 ty2)) →
    flatSem.do_app s1 op vs = some (s2, res2) ∧ state_rel s1 t1 ∧
      closSem.evaluate (xs, db, t) = (.Rval ws, t1) ∧ LIST_REL v_rel vs (REVERSE ws) ∧
      LENGTH xs = LENGTH vs ∧ op ≠ .Src .Opapp ∧ op ≠ .Src (.ThunkOp .ForceThunk) →
    ∃ res2' t1, closSem.evaluate ([compile_op tt op xs], db, t) = (res2', t1) ∧ state_rel s2 t1 ∧
      semanticPrimitivesProps.result_rel (LIST_REL v_rel) v_rel (evaluate.list_result res2) res2' := by
  exact early_op_from_to

/- HOL4: (∃test ty. op = Src (Test test ty)) ==>
  ^op_goal -/
theorem op_test {κ φ : Type} {op : flatLang.op} {s1 s2 : flatSem.state κ φ}
    {vs : List flatSem.v} {res2 : semanticPrimitives.result flatSem.v flatSem.v}
    {t t1 : closSem.state κ φ} {xs : List closLang.exp} {db ws : List closSem.v}
    {tt : backend_common.tra} :
    (∃ test ty, op = .Src (.Test test ty)) →
    flatSem.do_app s1 op vs = some (s2, res2) ∧ state_rel s1 t1 ∧
      closSem.evaluate (xs, db, t) = (.Rval ws, t1) ∧ LIST_REL v_rel vs (REVERSE ws) ∧
      LENGTH xs = LENGTH vs ∧ op ≠ .Src .Opapp ∧ op ≠ .Src (.ThunkOp .ForceThunk) →
    ∃ res2' t1, closSem.evaluate ([compile_op tt op xs], db, t) = (res2', t1) ∧ state_rel s2 t1 ∧
      semanticPrimitivesProps.result_rel (LIST_REL v_rel) v_rel (evaluate.list_result res2) res2' := by
  exact early_op_test

/- HOL4: evaluate (xs,db,t) = (Rval (witnesses ++ [Number i2; Number i1]),t1) /\
  backendProps$unsafe_index_bound (closSem$smallnum_witness_length t1.refs)
    witnesses = SOME bound /\
  do_arith a IntT [Litv (IntLit i1); Litv (IntLit i2)] =
    SOME (INR (Litv (IntLit result))) /\
  index_in_bounds bound i1 /\ index_in_bounds bound i2 /\
  index_in_bounds bound result ==>
  evaluate ([compile_smallnum_arith tt a xs],db,t) = (Rval [Number result],t1) -/
theorem evaluate_compile_smallnum_arith {κ φ : Type} {xs : List closLang.exp}
    {db witnesses : List closSem.v} {t t1 : closSem.state κ φ} {i1 i2 result : Int}
    {bound : Option Nat} {a : ast.arith} {tt : backend_common.tra} :
    closSem.evaluate (xs, db, t) = (.Rval (witnesses ++ [.Number i2, .Number i1]), t1) ∧
      backendProps.unsafe_index_bound (closSem.smallnum_witness_length t1.refs) witnesses =
        some bound ∧
      semanticPrimitives.do_arith a .IntT [.Litv (.IntLit i1), .Litv (.IntLit i2)] =
        some (.inr (.Litv (.IntLit result))) ∧
      semanticPrimitives.index_in_bounds bound i1 ∧ semanticPrimitives.index_in_bounds bound i2 ∧
      semanticPrimitives.index_in_bounds bound result →
    closSem.evaluate ([compile_smallnum_arith tt a xs], db, t) = (.Rval [.Number result], t1) := by
  exact early_evaluate_compile_smallnum_arith

/- HOL4: evaluate (xs,db,t) = (Rval (witnesses ++ [Number i2; Number i1]),t1) /\
  backendProps$unsafe_index_bound (closSem$smallnum_witness_length t1.refs)
    witnesses = SOME bound /\
  do_arith a IntT [Litv (IntLit i1); Litv (IntLit i2)] = SOME (INL exn) /\
  index_in_bounds bound i1 /\ index_in_bounds bound i2 ==>
  evaluate ([compile_smallnum_arith tt a xs],db,t) =
    (Rerr (Rraise (Block (backend_common$runtime_exn_tag div_tag) [])),t1) -/
theorem evaluate_compile_smallnum_arith_exn {κ φ : Type} {xs : List closLang.exp}
    {db witnesses : List closSem.v} {t t1 : closSem.state κ φ} {i1 i2 : Int}
    {bound : Option Nat} {a : ast.arith} {exn : semanticPrimitives.v} {tt : backend_common.tra} :
    closSem.evaluate (xs, db, t) = (.Rval (witnesses ++ [.Number i2, .Number i1]), t1) ∧
      backendProps.unsafe_index_bound (closSem.smallnum_witness_length t1.refs) witnesses =
        some bound ∧
      semanticPrimitives.do_arith a .IntT [.Litv (.IntLit i1), .Litv (.IntLit i2)] =
        some (.inl exn) ∧
      semanticPrimitives.index_in_bounds bound i1 ∧ semanticPrimitives.index_in_bounds bound i2 →
    closSem.evaluate ([compile_smallnum_arith tt a xs], db, t) =
      (.Rerr (.Rraise (.Block (runtime_exn_tag div_tag) [])), t1) := by
  exact early_evaluate_compile_smallnum_arith_exn

/- HOL4: evaluate (xs,db,t) = (Rval (witnesses ++ [Number i2; Number i1]),t1) /\
  backendProps$unsafe_index_bound (closSem$smallnum_witness_length t1.refs)
    witnesses = SOME bound /\
  semanticPrimitives$do_test test IntT
    (semanticPrimitives$Litv (IntLit i1))
    (semanticPrimitives$Litv (IntLit i2)) = Eq_val result /\
  index_in_bounds bound i1 /\ index_in_bounds bound i2 ==>
  evaluate ([compile_smallnum_test tt test xs],db,t) = (Rval [Boolv result],t1) -/
theorem evaluate_compile_smallnum_test {κ φ : Type} {xs : List closLang.exp}
    {db witnesses : List closSem.v} {t t1 : closSem.state κ φ} {i1 i2 : Int}
    {bound : Option Nat} {test : ast.test} {result : Prop} {tt : backend_common.tra} :
    closSem.evaluate (xs, db, t) = (.Rval (witnesses ++ [.Number i2, .Number i1]), t1) ∧
      backendProps.unsafe_index_bound (closSem.smallnum_witness_length t1.refs) witnesses =
        some bound ∧
      semanticPrimitives.do_test test .IntT (.Litv (.IntLit i1)) (.Litv (.IntLit i2)) =
        .Eq_val result ∧
      semanticPrimitives.index_in_bounds bound i1 ∧ semanticPrimitives.index_in_bounds bound i2 →
    closSem.evaluate ([compile_smallnum_test tt test xs], db, t) =
      (.Rval [closSem.Boolv result], t1) := by
  exact early_evaluate_compile_smallnum_test

/- HOL4: (∃a. op = Src (UnsafeIndexArith a)) ==>
  ^op_goal -/
theorem op_unsafe_arith {κ φ : Type} {op : flatLang.op} {s1 s2 : flatSem.state κ φ}
    {vs : List flatSem.v} {res2 : semanticPrimitives.result flatSem.v flatSem.v}
    {t t1 : closSem.state κ φ} {xs : List closLang.exp} {db ws : List closSem.v}
    {tt : backend_common.tra} :
    (∃ a, op = .Src (.UnsafeIndexArith a)) →
    flatSem.do_app s1 op vs = some (s2, res2) ∧ state_rel s1 t1 ∧
      closSem.evaluate (xs, db, t) = (.Rval ws, t1) ∧ LIST_REL v_rel vs (REVERSE ws) ∧
      LENGTH xs = LENGTH vs ∧ op ≠ .Src .Opapp ∧ op ≠ .Src (.ThunkOp .ForceThunk) →
    ∃ res2' t1, closSem.evaluate ([compile_op tt op xs], db, t) = (res2', t1) ∧ state_rel s2 t1 ∧
      semanticPrimitivesProps.result_rel (LIST_REL v_rel) v_rel (evaluate.list_result res2) res2' := by
  exact early_op_unsafe_arith

/- HOL4: (∃test. op = Src (UnsafeIndexTest test)) ==>
  ^op_goal -/
theorem op_unsafe_test {κ φ : Type} {op : flatLang.op} {s1 s2 : flatSem.state κ φ}
    {vs : List flatSem.v} {res2 : semanticPrimitives.result flatSem.v flatSem.v}
    {t t1 : closSem.state κ φ} {xs : List closLang.exp} {db ws : List closSem.v}
    {tt : backend_common.tra} :
    (∃ test, op = .Src (.UnsafeIndexTest test)) →
    flatSem.do_app s1 op vs = some (s2, res2) ∧ state_rel s1 t1 ∧
      closSem.evaluate (xs, db, t) = (.Rval ws, t1) ∧ LIST_REL v_rel vs (REVERSE ws) ∧
      LENGTH xs = LENGTH vs ∧ op ≠ .Src .Opapp ∧ op ≠ .Src (.ThunkOp .ForceThunk) →
    ∃ res2' t1, closSem.evaluate ([compile_op tt op xs], db, t) = (res2', t1) ∧ state_rel s2 t1 ∧
      semanticPrimitivesProps.result_rel (LIST_REL v_rel) v_rel (evaluate.list_result res2) res2' := by
  exact early_op_unsafe_test

/- HOL4: (?n. op = Src (FFI n)) ==>
  ^op_goal -/
theorem op_ffi {κ φ : Type} {op : flatLang.op} {s1 s2 : flatSem.state κ φ}
    {vs : List flatSem.v} {res2 : semanticPrimitives.result flatSem.v flatSem.v}
    {t t1 : closSem.state κ φ} {xs : List closLang.exp} {db ws : List closSem.v}
    {tt : backend_common.tra} :
    (∃ n, op = .Src (.FFI n)) →
    flatSem.do_app s1 op vs = some (s2, res2) ∧ state_rel s1 t1 ∧
      closSem.evaluate (xs, db, t) = (.Rval ws, t1) ∧ LIST_REL v_rel vs (REVERSE ws) ∧
      LENGTH xs = LENGTH vs ∧ op ≠ .Src .Opapp ∧ op ≠ .Src (.ThunkOp .ForceThunk) →
    ∃ res2' t1, closSem.evaluate ([compile_op tt op xs], db, t) = (res2', t1) ∧ state_rel s2 t1 ∧
      semanticPrimitivesProps.result_rel (LIST_REL v_rel) v_rel (evaluate.list_result res2) res2' := by
  exact early_op_ffi

/- HOL4: op = Id ==>
  ^op_goal -/
theorem op_id {κ φ : Type} {op : flatLang.op} {s1 s2 : flatSem.state κ φ}
    {vs : List flatSem.v} {res2 : semanticPrimitives.result flatSem.v flatSem.v}
    {t t1 : closSem.state κ φ} {xs : List closLang.exp} {db ws : List closSem.v}
    {tt : backend_common.tra} :
    op = .Id →
    flatSem.do_app s1 op vs = some (s2, res2) ∧ state_rel s1 t1 ∧
      closSem.evaluate (xs, db, t) = (.Rval ws, t1) ∧ LIST_REL v_rel vs (REVERSE ws) ∧
      LENGTH xs = LENGTH vs ∧ op ≠ .Src .Opapp ∧ op ≠ .Src (.ThunkOp .ForceThunk) →
    ∃ res2' t1, closSem.evaluate ([compile_op tt op xs], db, t) = (res2', t1) ∧ state_rel s2 t1 ∧
      semanticPrimitivesProps.result_rel (LIST_REL v_rel) v_rel (evaluate.list_result res2) res2' := by
  exact early_op_id

/- HOL4: op = Src Eval ==>
  ^op_goal -/
theorem op_eval {κ φ : Type} {op : flatLang.op} {s1 s2 : flatSem.state κ φ}
    {vs : List flatSem.v} {res2 : semanticPrimitives.result flatSem.v flatSem.v}
    {t t1 : closSem.state κ φ} {xs : List closLang.exp} {db ws : List closSem.v}
    {tt : backend_common.tra} :
    op = .Src .Eval →
    flatSem.do_app s1 op vs = some (s2, res2) ∧ state_rel s1 t1 ∧
      closSem.evaluate (xs, db, t) = (.Rval ws, t1) ∧ LIST_REL v_rel vs (REVERSE ws) ∧
      LENGTH xs = LENGTH vs ∧ op ≠ .Src .Opapp ∧ op ≠ .Src (.ThunkOp .ForceThunk) →
    ∃ res2' t1, closSem.evaluate ([compile_op tt op xs], db, t) = (res2', t1) ∧ state_rel s2 t1 ∧
      semanticPrimitivesProps.result_rel (LIST_REL v_rel) v_rel (evaluate.list_result res2) res2' := by
  exact early_op_eval

/- HOL4: ∀th_op. op = Src (ThunkOp th_op) ==> ^op_goal -/
theorem op_thunk {κ φ : Type} {op : flatLang.op} {s1 s2 : flatSem.state κ φ}
    {vs : List flatSem.v} {res2 : semanticPrimitives.result flatSem.v flatSem.v}
    {t t1 : closSem.state κ φ} {xs : List closLang.exp} {db ws : List closSem.v}
    {tt : backend_common.tra} :
    ∀ th_op : ast.thunk_op, op = .Src (.ThunkOp th_op) →
    flatSem.do_app s1 op vs = some (s2, res2) ∧ state_rel s1 t1 ∧
      closSem.evaluate (xs, db, t) = (.Rval ws, t1) ∧ LIST_REL v_rel vs (REVERSE ws) ∧
      LENGTH xs = LENGTH vs ∧ op ≠ .Src .Opapp ∧ op ≠ .Src (.ThunkOp .ForceThunk) →
    ∃ res2' t1, closSem.evaluate ([compile_op tt op xs], db, t) = (res2', t1) ∧ state_rel s2 t1 ∧
      semanticPrimitivesProps.result_rel (LIST_REL v_rel) v_rel (evaluate.list_result res2) res2' := by
  exact early_op_thunk

/- HOL4: ∀neq cs c.
    LENGTH (FST (SPLITP (λw:word8. (w = n2w (ORD c)) ⇔ ¬neq)
                       (MAP (n2w ∘ ORD) cs))) =
    LENGTH (FST (SPLITP (λx. (x = c) ⇔ ¬neq) cs)) -/
theorem scan_MAP_ORD :
    ∀ (neq : Prop) (cs : List char) (c : char),
      LENGTH (SPLITP (fun w : word8 => (w = n2w (ORD c)) ↔ ¬ neq) (MAP (n2w ∘ ORD) cs)).1 =
        LENGTH (SPLITP (fun x => (x = c) ↔ ¬ neq) cs).1 := by
  exact early_scan_MAP_ORD

/- HOL4: op = Src Aw8ScanEq ∨ op = Src Aw8ScanNeq ∨
  op = Src StrScanEq ∨ op = Src StrScanNeq ⇒
  ^op_goal -/
theorem op_scan {κ φ : Type} {op : flatLang.op} {s1 s2 : flatSem.state κ φ}
    {vs : List flatSem.v} {res2 : semanticPrimitives.result flatSem.v flatSem.v}
    {t t1 : closSem.state κ φ} {xs : List closLang.exp} {db ws : List closSem.v}
    {tt : backend_common.tra} :
    op = .Src .Aw8ScanEq ∨ op = .Src .Aw8ScanNeq ∨ op = .Src .StrScanEq ∨
      op = .Src .StrScanNeq →
    flatSem.do_app s1 op vs = some (s2, res2) ∧ state_rel s1 t1 ∧
      closSem.evaluate (xs, db, t) = (.Rval ws, t1) ∧ LIST_REL v_rel vs (REVERSE ws) ∧
      LENGTH xs = LENGTH vs ∧ op ≠ .Src .Opapp ∧ op ≠ .Src (.ThunkOp .ForceThunk) →
    ∃ res2' t1, closSem.evaluate ([compile_op tt op xs], db, t) = (res2', t1) ∧ state_rel s2 t1 ∧
      semanticPrimitivesProps.result_rel (LIST_REL v_rel) v_rel (evaluate.list_result res2) res2' := by
  exact early_op_scan

/- HOL4: ^op_goal -/
theorem compile_op_correct {κ φ : Type} {op : flatLang.op} {s1 s2 : flatSem.state κ φ}
    {vs : List flatSem.v} {res2 : semanticPrimitives.result flatSem.v flatSem.v}
    {t t1 : closSem.state κ φ} {xs : List closLang.exp} {db ws : List closSem.v}
    {tt : backend_common.tra} :
    flatSem.do_app s1 op vs = some (s2, res2) ∧ state_rel s1 t1 ∧
      closSem.evaluate (xs, db, t) = (.Rval ws, t1) ∧ LIST_REL v_rel vs (REVERSE ws) ∧
      LENGTH xs = LENGTH vs ∧ op ≠ .Src .Opapp ∧ op ≠ .Src (.ThunkOp .ForceThunk) →
    ∃ res2' t1, closSem.evaluate ([compile_op tt op xs], db, t) = (res2', t1) ∧ state_rel s2 t1 ∧
      semanticPrimitivesProps.result_rel (LIST_REL v_rel) v_rel (evaluate.list_result res2) res2' := by
  exact early_compile_op_correct

/- HOL4: !x y xs. v_rel x y /\ flatSem$v_to_words x = SOME xs ==>
           ?ys. closSem$v_to_words y = SOME xs

The bound variable `ys` does not occur in its scope; its type is a type variable of the HOL4 theorem. -/
theorem v_rel_to_words {α : Type} [Nonempty α] :
    ∀ (x : flatSem.v) (y : closSem.v) (xs : List word64),
      v_rel x y ∧ flatSem.v_to_words x = some xs →
      ∃ _ys : α, closSem.v_to_words y = some xs := by
  exact early_v_rel_to_words (α := α)

/- HOL4: !x y s. v_rel x y /\ flatSem$v_to_mlstring x = SOME s ==>
          closSem$v_to_mlstring y = SOME s -/
theorem v_rel_to_mlstring :
    ∀ (x : flatSem.v) (y : closSem.v) (s : mlstring),
      v_rel x y ∧ flatSem.v_to_mlstring x = some s → closSem.v_to_mlstring y = some s := by
  exact early_v_rel_to_mlstring

/- HOL4: do_eval xs s.eval_config = SOME res /\
  state_rel s t /\
  LIST_REL v_rel xs ys ==>
  ?decs exps eval_config t'.
  state_rel (s with <|eval_config := eval_config;
                      ptr_eq_oracle := shift_seq 1 s.ptr_eq_oracle|>) t' /\
  res = (decs, eval_config, Unitv) /\
  do_install ys t = (if t'.clock = 0
    then (Rerr (Rabort Rtimeout_error), t')
    else (Rval (exps ++ compile [] [Con None NONE []]), dec_clock 1 t')) /\
  no_Mat_decs decs /\
  (?envv dsv. xs = [envv; dsv]) /\
  (t'.clock <> 0 ==> exps = compile_decs decs) -/
theorem do_eval_install {κ φ : Type} {xs : List flatSem.v} {ys : List closSem.v}
    {s : flatSem.state κ φ} {t : closSem.state κ φ}
    {res : List flatLang.exp × flatSem.install_config κ × flatSem.v} :
    flatSem.do_eval xs s.eval_config = some res ∧ state_rel s t ∧ LIST_REL v_rel xs ys →
    ∃ (decs : List flatLang.exp) (exps : List closLang.exp)
      (eval_config : flatSem.install_config κ) (t' : closSem.state κ φ),
      state_rel { s with eval_config := eval_config,
                         ptr_eq_oracle := shift_seq 1 s.ptr_eq_oracle } t' ∧
      res = (decs, eval_config, flatSem.Unitv) ∧
      closSem.do_install ys t =
        (if t'.clock = 0 then (.Rerr (.Rabort .Rtimeout_error), t')
         else (.Rval (exps ++ compile [] [.Con .None none []]), closSem.dec_clock 1 t')) ∧
      no_Mat_decs decs ∧
      (∃ envv dsv, xs = [envv, dsv]) ∧
      (t'.clock ≠ 0 → exps = compile_decs decs) := by
  exact early_do_eval_install

/- HOL4: !P. (!exp'. flat_to_clos$compile m [exp] = [exp'] ==> P [exp']) ==>
  P (flat_to_clos$compile m [exp]) -/
theorem compile_single_DEEP_INTRO {m : List (Option mlstring)} {exp : flatLang.exp} :
    ∀ P : List closLang.exp → Prop,
      (∀ exp', compile m [exp] = [exp'] → P [exp']) → P (compile m [exp]) := by
  intro P h
  have e := HD_compile (m := m) (x := exp)
  exact e ▸ h _ e.symm

/- HOL4: state_rel s1 s2 ∧
  LIST_REL v_rel vs ys ⇒
    (update_thunk [Loc v ptr] s1.refs vs = SOME refs1 ⇒
       ∃refs2. update_thunk [RefPtr v ptr] s2.refs ys = SOME refs2 ∧
               state_rel (s1 with refs := refs1) (s2 with refs := refs2)) -/
theorem rel_update_thunk {κ φ : Type} {s1 : flatSem.state κ φ} {s2 : closSem.state κ φ}
    {vs : List flatSem.v} {ys : List closSem.v} {v : Prop} {ptr : Nat}
    {refs1 : List (semanticPrimitives.store_v flatSem.v)} :
    state_rel s1 s2 ∧ LIST_REL v_rel vs ys →
    (flatSem.update_thunk [.Loc v ptr] s1.refs vs = some refs1 →
      ∃ refs2, closSem.update_thunk [.RefPtr v ptr] s2.refs ys = some refs2 ∧
        state_rel { s1 with refs := refs1 } { s2 with refs := refs2 }) := by
  exact early_rel_update_thunk

/- HOL4: ∀s ds res1 s1 t.
    evaluate_decs s ds = (s1,res1) ∧ state_rel s t ∧ no_Mat_decs ds ∧ res1 ≠ SOME (Rabort Rtype_error) ⇒
    ∃res2 t1.
      evaluate (compile_decs ds,[],t) = (res2,t1) ∧ state_rel s1 t1 ∧
      ∃v. (let
             res1' = case res1 of NONE => Rval v | SOME e => Rerr e
           in
             result_rel (LIST_REL (λx y. T)) v_rel res1' res2)

The source takes this statement from `compile_correct` (its last conjunct); the statement is the saved one. -/
theorem compile_decs_correct {α κ φ : Type} [Nonempty α] :
    ∀ (s : flatSem.state κ φ) (ds : List flatLang.exp)
      (res1 : Option (semanticPrimitives.error_result flatSem.v)) (s1 : flatSem.state κ φ)
      (t : closSem.state κ φ),
      flatSem.evaluate_decs s ds = (s1, res1) ∧ state_rel s t ∧ no_Mat_decs ds ∧
        res1 ≠ some (.Rabort .Rtype_error) →
      ∃ res2 t1,
        closSem.evaluate (compile_decs ds, [], t) = (res2, t1) ∧ state_rel s1 t1 ∧
        ∃ v : List α,
          let res1' : semanticPrimitives.result (List α) flatSem.v :=
            match res1 with
            | none => .Rval v
            | some e => .Rerr e
          semanticPrimitivesProps.result_rel (LIST_REL (fun _ _ => True)) v_rel res1' res2 := by
  exact (compile_correct (α := α)).2

/- HOL4: evaluate_decs s1 decs = res_tup /\
  evaluate (compile_decs decs, [], s2) = (res2, t2) /\
  state_rel s1 s2 /\ no_Mat_decs decs /\
  SND res_tup ≠ SOME (Rabort Rtype_error) ==>
  state_rel (FST res_tup) t2 /\
  result_rel (\x y. T) v_rel
    (case SND res_tup of NONE => Rval [] | SOME e => Rerr e) res2

The elements of the list `[]` have a general type, here `α`. -/
theorem compile_decs_correct2 {κ φ α : Type} {s1 : flatSem.state κ φ} {decs : List flatLang.exp}
    {res_tup : flatSem.state κ φ × Option (semanticPrimitives.error_result flatSem.v)}
    {s2 t2 : closSem.state κ φ} {res2 : semanticPrimitives.result (List closSem.v) closSem.v} :
    flatSem.evaluate_decs s1 decs = res_tup ∧
      closSem.evaluate (compile_decs decs, [], s2) = (res2, t2) ∧ state_rel s1 s2 ∧
      no_Mat_decs decs ∧ res_tup.2 ≠ some (.Rabort .Rtype_error) →
    state_rel res_tup.1 t2 ∧
    semanticPrimitivesProps.result_rel (fun _ _ => True) v_rel
      (match res_tup.2 with
        | none => (.Rval [] : semanticPrimitives.result (List α) flatSem.v)
        | some e => .Rerr e) res2 := by
  rcases res_tup with ⟨t,r⟩
  rintro ⟨h,g,hs,hn,hr⟩
  obtain ⟨z,w,hz,hw,a,ha⟩ :=
    compile_decs_correct (α := Unit) s1 decs r t s2 ⟨h,hs,hn,hr⟩
  rw [g] at hz
  cases hz
  refine ⟨hw,?_⟩
  cases r <;> cases res2 <;> simp_all [semanticPrimitivesProps.result_rel]

/- HOL4: FST = (\(a, b). a) /\ SND = (\(a, b). b) -/
theorem FST_SND_EQ_CASE {α β γ δ : Type} :
    (Prod.fst : α × β → α) = (fun (a, _) => a) ∧
    (Prod.snd : γ × δ → δ) = (fun (_, b) => b) := by exact ⟨rfl,rfl⟩

/- HOL4: 0 < max_app ⇒
  (evaluate (compile_prog ds,[], initial_state ffi max_app FEMPTY co cc pe k) =
   case evaluate (compile_decs ds,[],
          initial_state' (has_install_list (compile_decs ds)) ffi max_app FEMPTY co cc pe k) of
   | (Rval vs1,s1) => (Rval (Unit::vs1),s1)
   | res => res) -/
theorem evaluate_compile_prog_initial_state {κ φ : Type} {max_app : Nat} {ds : List flatLang.exp}
    {ffi : ffi.ffi_state φ} {co : closSem.clos_co κ} {cc : closLang.clos_cc κ}
    {pe : Nat → Nat → Prop} {k : Nat} :
    0 < max_app →
    closSem.evaluate (compile_prog ds, [], closSem.initial_state ffi max_app FEMPTY co cc pe k) =
      match closSem.evaluate (compile_decs ds, [],
          initial_state' (closLang.has_install_list (compile_decs ds)) ffi max_app FEMPTY co cc
            pe k) with
      | (.Rval vs1, s1) => (.Rval (closSem.Unit :: vs1), s1)
      | res => res := by
  intro hm
  obtain ⟨en,ec,ev,_,el,_,_,eo,ef,_⟩ := closSem.evaluate_def (κ := κ) (φ := φ)
  have n1 : Num 1 = 1 := by
    have h : ∃ n : Nat, if (0 : Int) ≤ 1 then (1 : Int) = (n : Int) else (1 : Int) = -(n : Int) :=
      ⟨1, by simp⟩
    have hh := Classical.epsilon_spec h
    change (if (0 : Int) ≤ 1 then (1 : Int) = (Num 1 : Int) else (1 : Int) = -(Num 1 : Int)) at hh
    simp at hh
    omega
  have init (b : Prop) :
      closSem.evaluate ([clos_interp.compile_init b], [],
        closSem.initial_state ffi max_app FEMPTY co cc pe k) =
        (.Rval [closSem.Unit], initial_state' b ffi max_app FEMPTY co cc pe k) := by
    by_cases hb : b <;>
      simp [clos_interp.compile_init,hb,el,ec,eo,ev,en,ef,closSem.initial_state,
        closSem.do_app,closSem.do_int_app,REVERSE,HD,EL,TL,closSem.get_global,n1,
        REPLICATE,LUPDATE,initial_state',show 1 ≤ max_app from hm,closSem.Unit,tuple_tag]
  rw [compile_prog, clos_interp.attach_interpreter]
  cases compile_decs ds with
  | nil => simp [en,init]
  | cons x xs =>
    simp only [ec,init,HD]
    cases h : closSem.evaluate (x :: xs, [], initial_state' (closLang.has_install_list (x :: xs)) ffi max_app FEMPTY co cc pe k)
    rename_i r s
    cases r <;> rfl

/- HOL4: 0 < max_app ⇒
  (FST (evaluate (compile_prog ds,[], initial_state ffi max_app FEMPTY co cc pe k)) = Rerr e ⇔
   FST (evaluate (compile_decs ds,[], initial_state' (has_install_list (compile_decs ds))
                                                    ffi max_app FEMPTY co cc pe k)) = Rerr e) -/
theorem evaluate_compile_prog_initial_state_FST_Err {κ φ : Type} {max_app : Nat}
    {ds : List flatLang.exp} {ffi : ffi.ffi_state φ} {co : closSem.clos_co κ}
    {cc : closLang.clos_cc κ} {pe : Nat → Nat → Prop} {k : Nat}
    {e : semanticPrimitives.error_result closSem.v} :
    0 < max_app →
    ((closSem.evaluate
        (compile_prog ds, [], closSem.initial_state ffi max_app FEMPTY co cc pe k)).1 = .Rerr e ↔
      (closSem.evaluate (compile_decs ds, [],
        initial_state' (closLang.has_install_list (compile_decs ds)) ffi max_app FEMPTY co cc
          pe k)).1 = .Rerr e) := by
  intro h
  rw [evaluate_compile_prog_initial_state h]
  split <;> simp_all

/- HOL4: 0 < max_app /\ no_Mat_decs ds /\ install_config_rel' ec co cc ==>
   flatSem$semantics ec (ffi:'ffi ffi_state) pe ds ≠ Fail ==>
   closSem$semantics ffi max_app FEMPTY co cc pe (compile_prog ds) =
   flatSem$semantics ec ffi pe ds -/
theorem compile_semantics' {κ φ : Type} {max_app : Nat} {ds : List flatLang.exp}
    {ec : flatSem.install_config κ} {co : closSem.clos_co κ} {cc : closLang.clos_cc κ}
    {ffi : ffi.ffi_state φ} {pe : Nat → Nat → Prop} :
    0 < max_app ∧ no_Mat_decs ds ∧ install_config_rel' ec co cc →
    flatSem.semantics ec ffi pe ds ≠ .Fail →
    closSem.semantics ffi max_app FEMPTY co cc pe (compile_prog ds) =
      flatSem.semantics ec ffi pe ds := by
  rintro ⟨hm,hd,hi⟩ hf
  let f := fun k => flatSem.evaluate_decs (flatSem.initial_state ffi k ec pe) ds
  let g := fun k => closSem.evaluate (compile_prog ds, [],
    closSem.initial_state ffi max_app FEMPTY co cc pe k)
  have hn : ¬ ∃ k, (f k).2 = some (.Rabort .Rtype_error) := by
    intro h
    apply hf
    unfold flatSem.semantics
    rw [if_pos h]
  let src := fun (r : Option (semanticPrimitives.error_result flatSem.v)) (oc : _root_.ffi.outcome) =>
    match r, oc with
    | some (.Rabort (.Rffi_error e)), oc => oc = _root_.ffi.outcome.FFI_outcome e
    | some (.Rabort _), _ => False
    | _, oc => oc = _root_.ffi.outcome.Success
  let tgt := fun (r : semanticPrimitives.result (List closSem.v) closSem.v) (oc : _root_.ffi.outcome) =>
    match r with
    | .Rerr (.Rabort .Rtimeout_error) => False
    | .Rerr (.Rabort (.Rffi_error e)) => oc = _root_.ffi.outcome.FFI_outcome e
    | _ => oc = _root_.ffi.outcome.Success
  have sim (k : Nat) : (g k).2.ffi = (f k).1.ffi ∧
      (g k).1 ≠ .Rerr (.Rabort .Rtype_error) ∧
      ∀ oc, tgt (g k).1 oc ↔ src (f k).2 oc := by
    have hnt : (f k).2 ≠ some (.Rabort .Rtype_error) := fun h => hn ⟨k,h⟩
    let st := initial_state' (closLang.has_install_list (compile_decs ds)) ffi max_app FEMPTY co cc pe k
    generalize he : closSem.evaluate (compile_decs ds,[],st) = w
    obtain ⟨r,s⟩ := w
    have hs : state_rel (flatSem.initial_state ffi k ec pe) st := state_rel_initial_state ⟨hm,hi⟩
    have h := compile_decs_correct2 (α := Unit) (res_tup := f k) ⟨rfl,he,hs,hd,hnt⟩
    have heq := h.1.2.1.symm
    have hr := h.2
    unfold g
    rw [evaluate_compile_prog_initial_state hm]
    dsimp [st] at he
    rw [he]
    generalize (f k).2 = z at hnt hr ⊢
    rcases z with _ | (a | (_|_|e)) <;> rcases r with _ | (_ | a') <;>
      simp [semanticPrimitivesProps.result_rel,semanticPrimitivesProps.exc_rel,src,tgt,heq] at hr hnt ⊢
    all_goals try subst_vars
    all_goals simp [*]
  have ng : ¬∃ k, (g k).1 = .Rerr (.Rabort .Rtype_error) :=
    fun ⟨k,hk⟩ => (sim k).2.1 hk
  have eq : (fun res => ∃ k r s oc, g k = (r,s) ∧ tgt r oc ∧ res = _root_.ffi.behaviour.Terminate oc s.ffi.io_events) =
      (fun res => ∃ k s r oc, f k = (s,r) ∧ src r oc ∧ res = _root_.ffi.behaviour.Terminate oc s.ffi.io_events) := by
    funext res; apply propext
    constructor
    · rintro ⟨k,r,s,oc,he,ho,rfl⟩
      have h := sim k
      rw [he] at h
      exact ⟨k,_,_,oc,rfl,(h.2.2 oc).mp ho,by rw [← h.1]⟩
    · rintro ⟨k,s,r,oc,he,ho,rfl⟩
      have h := sim k
      rw [he] at h
      exact ⟨k,_,_,oc,rfl,(h.2.2 oc).mpr ho,by rw [h.1]⟩
  have io : (fun k => llist.fromList (g k).2.ffi.io_events) =
      (fun k => llist.fromList (f k).1.ffi.io_events) := by
    funext k; rw [(sim k).1]
  unfold closSem.semantics flatSem.semantics
  dsimp only
  rw [if_neg hn,if_neg ng]
  have congr2 {A B C : Type} (op : A → B → C) {a a' : A} {b b' : B}
      (e : a = a') (e' : b = b') : op a b = op a' b' := by rw [e,e']
  exact congr2 (fun p q => match option_some p with
    | some res => res
    | none => _root_.ffi.behaviour.Diverge (build_lprefix_lub (IMAGE q UNIV))) eq io

/- HOL4: install_config_rel ic co cc ⇔
    (∀i. no_Mat_decs (SND (ic.compile_oracle i))) ∧
    co = pure_co inc_compile_decs ∘ ic.compile_oracle ∧
    ic.compile = pure_cc inc_compile_decs cc -/
def install_config_rel {κ α β : Type} (ic : flatSem.install_config κ)
    (co : Nat → κ × (List closLang.exp × List α))
    (cc : κ → List closLang.exp × List β →Option (mlstring × List word64 × κ)) : Prop :=
  (∀ i, no_Mat_decs (ic.compile_oracle i).2) ∧
  co = pure_co inc_compile_decs ∘ ic.compile_oracle ∧
  ic.compile = pure_cc inc_compile_decs cc

/- HOL4: pure_co (insert_interp ## I) ∘ pure_co inc_compile_decs' ∘ f =
  pure_co inc_compile_decs ∘ f ∧
  pure_cc inc_compile_decs' (pure_cc (insert_interp ## I) cc) =
  pure_cc inc_compile_decs cc

The element types of the second lists (`α`, `β`), the types of configurations and the result type of `cc` are
general and independent, as in HOL4. -/
theorem inc_compile_decs_intro {ι κ κ' δ α β : Type} {f : ι → κ × List flatLang.exp}
    {cc : κ' → List closLang.exp × List β → δ} :
    pure_co (PAIR_MAP clos_interp.insert_interp I) ∘
        pure_co (inc_compile_decs' : _ → List closLang.exp × List α) ∘ f =
      pure_co (inc_compile_decs : _ → List closLang.exp × List α) ∘ f ∧
    pure_cc inc_compile_decs' (pure_cc (PAIR_MAP clos_interp.insert_interp I) cc) =
      pure_cc inc_compile_decs cc := by exact ⟨rfl,rfl⟩

/- HOL4: 0 < max_app ∧ no_Mat_decs ds ∧ install_config_rel ec co cc ⇒
  semantics ec ffi pe ds ≠ Fail ⇒
  semantics ffi max_app FEMPTY co cc pe (compile_prog ds) =
  semantics ec ffi pe ds -/
theorem compile_semantics {κ φ : Type} {max_app : Nat} {ds : List flatLang.exp}
    {ec : flatSem.install_config κ} {co : closSem.clos_co κ} {cc : closLang.clos_cc κ}
    {ffi : ffi.ffi_state φ} {pe : Nat → Nat → Prop} :
    0 < max_app ∧ no_Mat_decs ds ∧ install_config_rel ec co cc →
    flatSem.semantics ec ffi pe ds ≠ .Fail →
    closSem.semantics ffi max_app FEMPTY co cc pe (compile_prog ds) =
      flatSem.semantics ec ffi pe ds := by
  rintro ⟨hm,hd,hi,rfl,hc⟩ hf
  let co' : closSem.clos_co κ := pure_co inc_compile_decs' ∘ ec.compile_oracle
  let cc' := pure_cc (PAIR_MAP clos_interp.insert_interp I) cc
  have hrel : install_config_rel' ec co' cc' := ⟨hi,rfl,hc⟩
  have he := compile_semantics' (ffi := ffi) (pe := pe) ⟨hm,hd,hrel⟩ hf
  have hne := he.symm ▸ hf
  exact (clos_interpProof.semantics_attach_interpreter (co := co') (cc := cc)
    (xs := compile_decs ds) (pe := pe) (io := ffi) hne ⟨fun _ => rfl,hm⟩).trans he

/- HOL4: closProps$contains_App_SOME ma (xs ++ ys) <=>
  closProps$contains_App_SOME ma xs \/ closProps$contains_App_SOME ma ys -/
theorem contains_App_SOME_APPEND {ma : Nat} {xs ys : List closLang.exp} :
    closProps.contains_App_SOME ma (xs ++ ys) ↔
      closProps.contains_App_SOME ma xs ∨ closProps.contains_App_SOME ma ys := by
  induction xs with
  | nil => simp [closProps.contains_App_SOME]
  | cons x xs ih =>
    cases xs with
    | nil => cases ys <;> simp [closProps.contains_App_SOME]
    | cons y ys => simp [closProps.contains_App_SOME] at ih ⊢; grind

/- HOL4: set_globals (CopyWord_checked trace source_array alloc_new) = {||} /\
  esgc_free (CopyWord_checked trace source_array alloc_new) /\
  no_mti (CopyWord_checked trace source_array alloc_new) /\
  every_Fn_vs_NONE [CopyWord_checked trace source_array alloc_new] /\
  ~contains_App_SOME max_app [CopyWord_checked trace source_array alloc_new] -/
theorem CopyWord_checked_props {trace : backend_common.tra} {source_array alloc_new : Prop}
    {max_app : Nat} :
    closProps.set_globals (CopyWord_checked trace source_array alloc_new) = EMPTY_BAG ∧
    closProps.esgc_free (CopyWord_checked trace source_array alloc_new) ∧
    closProps.no_mti (CopyWord_checked trace source_array alloc_new) ∧
    closProps.every_Fn_vs_NONE [CopyWord_checked trace source_array alloc_new] ∧
    ¬ closProps.contains_App_SOME max_app [CopyWord_checked trace source_array alloc_new] := by
 
  by_cases h : source_array <;> by_cases k : alloc_new <;>
    simp [CopyWord_checked,h,k,closProps.set_globals, closProps.elist_globals, closProps.op_gbag, bag_zero,
    closProps.esgc_free, closProps.no_mti, closProps.every_Fn_vs_NONE, closProps.contains_App_SOME]

/- HOL4: EVERY P xs /\ ~ NULL xs ==> P (HD xs) -/
theorem EVERY_IMP_HD {α : Type} [Nonempty α] {P : α → Prop} {xs : List α} :
    EVERY P xs ∧ ¬ NULL xs → P (HD xs) := by cases xs <;> simp [EVERY,NULL,HD] <;> grind

/- HOL4: !es. closProps$elist_globals es = {||} <=>
        !e. MEM e es ==> set_globals e = {||} -/
theorem elist_globals_empty :
    ∀ es : List closLang.exp,
      closProps.elist_globals es = EMPTY_BAG ↔
        ∀ e, MEM e es → closProps.set_globals e = EMPTY_BAG := by
  intro es
  induction es with
  | nil => simp [MEM,closProps.elist_globals]
  | cons e es ih =>
    have h (b c : bag Nat) : BAG_UNION b c = EMPTY_BAG ↔ b = EMPTY_BAG ∧ c = EMPTY_BAG := by
      constructor
      · intro he
        constructor <;> funext n <;> have hn := congrFun he n <;>
          simp [BAG_UNION, EMPTY_BAG] at hn ⊢ <;> omega
      · rintro ⟨rfl,rfl⟩; exact bag_zero _
    rw [closProps.elist_globals,h,ih]
    simp [MEM]

end flat_to_closProof

namespace Aux.M9PartC
open HOL flat_to_clos flat_to_closProof

theorem constants_props {xs : List closLang.exp} {cs : List closLang.const} (ma : Nat)
    (h : dest_Constants xs = some cs) :
    closProps.elist_globals xs = EMPTY_BAG ∧ EVERY closProps.esgc_free xs ∧
    EVERY closProps.no_mti xs ∧ closProps.every_Fn_vs_NONE xs ∧
    ¬closProps.contains_App_SOME ma xs := by
  have hr := dest_Constants_IMP xs cs h
  clear h
  induction xs generalizing cs with
  | nil => simp [closProps.elist_globals, EVERY, closProps.every_Fn_vs_NONE, closProps.contains_App_SOME]
  | cons x xs ih =>
    cases cs with
    | nil => simp [LIST_REL] at hr
    | cons c cs =>
      rw [LIST_REL] at hr
      obtain ⟨a,b,d,e,f⟩ := ih hr.2
      rw [← List.singleton_append, globals_append, fn_append, contains_App_SOME_APPEND, every_append]
      rcases dest_Constant_IMP.mp hr.1 with ⟨_,rfl⟩ | ⟨_,_,rfl,rfl⟩ | ⟨_,_,rfl,rfl⟩ <;>
        simp [a,b,d,e,f,EVERY,closProps.set_globals, closProps.elist_globals, closProps.op_gbag, bag_zero,
    closProps.esgc_free, closProps.no_mti, closProps.every_Fn_vs_NONE, closProps.contains_App_SOME]

end Aux.M9PartC

namespace flat_to_closProof
open HOL misc backend_common flat_to_clos
open mlstring (mlstring explode)
open flatLang (encode_ctor_tag)
open flatProps (no_Mat no_Mat_decs)
open backendProps (pure_co pure_cc)
open clos_interp (clos_interpreter)
open Aux.M9PartC

/- HOL4: set_globals (SmartCons t tag xs) = elist_globals xs -/
theorem set_globals_SmartCons {t : backend_common.tra} {tag : Nat} {xs : List closLang.exp} :
    closProps.set_globals (SmartCons t tag xs) = closProps.elist_globals xs := by
  unfold SmartCons
  split
  · cases xs <;> simp_all [NULL,closProps.set_globals,closProps.elist_globals,closProps.op_gbag,bag_zero]
  · split
    · simp [closProps.set_globals,closProps.op_gbag,bag_zero]
    · rename_i cs h
      have hp := (constants_props 1 h).1
      simp [closProps.set_globals,closProps.elist_globals,closProps.op_gbag,bag_zero,hp]

/- HOL4: esgc_free (SmartCons t tag xs) = EVERY esgc_free xs -/
theorem esgc_free_SmartCons {t : backend_common.tra} {tag : Nat} {xs : List closLang.exp} :
    closProps.esgc_free (SmartCons t tag xs) ↔ EVERY closProps.esgc_free xs := by
  unfold SmartCons
  split
  · cases xs <;> simp_all [NULL,closProps.esgc_free, EVERY]
  · split
    · simp [closProps.esgc_free, every_iff]
    · rename_i cs h
      have hp := (constants_props 1 h).2.1
      simp [closProps.esgc_free,hp]

/- HOL4: (∀e. FINITE_BAG (flatProps$set_globals e)) ∧
  (∀e. FINITE_BAG (flatProps$elist_globals e)) -/
theorem flat_FINITE_BAG_set_globals :
    (∀ e, FINITE_BAG (flatProps.set_globals e)) ∧
    (∀ e, FINITE_BAG (flatProps.elist_globals e)) := by
  have hop (op : flatLang.op) : FINITE_BAG (flatProps.op_gbag op) := by
    unfold flatProps.op_gbag
    split <;> first | exact finite_empty | exact finite_insert finite_empty
  apply flatProps.set_globals.mutual_induct
  all_goals intros
  all_goals first | rw [flatProps.set_globals] | rw [flatProps.elist_globals]
  all_goals repeat' first | assumption | exact finite_empty | apply finite_union | apply hop

/- HOL4: (∀e. FINITE_BAG (closProps$set_globals e)) ∧
  (∀e. FINITE_BAG (closProps$elist_globals e)) -/
theorem clos_FINITE_BAG_set_globals :
    (∀ e, FINITE_BAG (closProps.set_globals e)) ∧
    (∀ e, FINITE_BAG (closProps.elist_globals e)) := by
  have hop (op : closLang.op) : FINITE_BAG (closProps.op_gbag op) := by
    unfold closProps.op_gbag
    split <;> first | exact finite_empty | exact finite_insert finite_empty
  apply closProps.set_globals.mutual_induct
  all_goals intros
  all_goals first | rw [closProps.set_globals] | rw [closProps.elist_globals]
  all_goals repeat' first | assumption | exact finite_empty | apply finite_union | apply hop

/- HOL4: ∀xs.
    BAG_IMAGE SUC (FOLDR $⊎ {||} (MAP flatProps$set_globals xs)) =
    FOLDR $⊎ {||} (MAP (BAG_IMAGE SUC o set_globals) xs) ∧
    FINITE_BAG (FOLDR $⊎ {||} (MAP flatProps$set_globals xs)) -/
theorem BAG_IMAGE_FOLDR_lemma :
    ∀ xs : List flatLang.exp,
      BAG_IMAGE Nat.succ (FOLDR BAG_UNION EMPTY_BAG (MAP flatProps.set_globals xs)) =
        FOLDR BAG_UNION EMPTY_BAG (MAP (BAG_IMAGE Nat.succ ∘ flatProps.set_globals) xs) ∧
      FINITE_BAG (FOLDR BAG_UNION EMPTY_BAG (MAP flatProps.set_globals xs)) := by
  intro xs
  induction xs with
  | nil => exact ⟨image_empty,finite_empty⟩
  | cons x xs ih =>
    simp only [MAP,FOLDR,List.map_cons,List.foldr_cons,Function.comp_apply,image_union] at *
    rw [ih.1]
    exact ⟨rfl,finite_union (flat_FINITE_BAG_set_globals.1 x) ih.2⟩

/- HOL4: set_globals (compile_smallnum_div t op xs) = elist_globals xs /\
  (esgc_free (compile_smallnum_div t op xs) = EVERY esgc_free xs) /\
  (no_mti (compile_smallnum_div t op xs) = EVERY no_mti xs) /\
  (every_Fn_vs_NONE [compile_smallnum_div t op xs] = every_Fn_vs_NONE xs) /\
  (contains_App_SOME max_app [compile_smallnum_div t op xs] =
   contains_App_SOME max_app xs) -/
theorem compile_smallnum_div_props {t : backend_common.tra} {op : backend_common.smallnum_op}
    {xs : List closLang.exp} {max_app : Nat} :
    closProps.set_globals (compile_smallnum_div t op xs) = closProps.elist_globals xs ∧
    (closProps.esgc_free (compile_smallnum_div t op xs) ↔ EVERY closProps.esgc_free xs) ∧
    (closProps.no_mti (compile_smallnum_div t op xs) ↔ EVERY closProps.no_mti xs) ∧
    (closProps.every_Fn_vs_NONE [compile_smallnum_div t op xs] ↔
      closProps.every_Fn_vs_NONE xs) ∧
    (closProps.contains_App_SOME max_app [compile_smallnum_div t op xs] ↔
      closProps.contains_App_SOME max_app xs) := by
  have vars (n : Nat) (f : Nat → Nat) :
      closProps.elist_globals (GENLIST (fun i => closLang.exp.Var t (f i)) n) = EMPTY_BAG ∧
      (∀ x ∈ GENLIST (fun i => closLang.exp.Var t (f i)) n, closProps.esgc_free x) ∧
      (∀ x ∈ GENLIST (fun i => closLang.exp.Var t (f i)) n, closProps.no_mti x) ∧
      closProps.every_Fn_vs_NONE (GENLIST (fun i => closLang.exp.Var t (f i)) n) ∧
      ¬closProps.contains_App_SOME max_app (GENLIST (fun i => closLang.exp.Var t (f i)) n) := by
    induction n generalizing f with
    | zero => simp [GENLIST,closProps.elist_globals,closProps.every_Fn_vs_NONE,closProps.contains_App_SOME]
    | succ n ih =>
      obtain ⟨a,b,c,d,e⟩ := ih (fun i => f (i+1))
      rw [genlist_cons]
      rw [← List.singleton_append, fn_append, contains_App_SOME_APPEND,globals_append]
      simp [a,d,e,closProps.set_globals,closProps.elist_globals,bag_zero,
        closProps.esgc_free,closProps.no_mti,closProps.every_Fn_vs_NONE,closProps.contains_App_SOME]
      exact ⟨b,c⟩
  have hvars (n : Nat) := vars n id
  simp only [id_eq] at hvars
  have a (n : Nat) := (hvars n).1
  have d (n : Nat) := (hvars n).2.2.2.1
  have e (n : Nat) := (hvars n).2.2.2.2
  by_cases h : LENGTH xs = 3 <;>
    simp [compile_smallnum_div,closProps.set_globals, closProps.elist_globals, closProps.op_gbag, bag_zero,
    closProps.esgc_free, closProps.no_mti, closProps.every_Fn_vs_NONE, closProps.contains_App_SOME, every_iff,a,d,e,h]
  all_goals exact ⟨fun _ => (hvars _).2.1,fun _ => (hvars _).2.2.1⟩

/- HOL4: set_globals (compile_trunc_div t is_div k xs) = elist_globals xs /\
  (esgc_free (compile_trunc_div t is_div k xs) = EVERY esgc_free xs) /\
  (no_mti (compile_trunc_div t is_div k xs) = EVERY no_mti xs) /\
  (every_Fn_vs_NONE [compile_trunc_div t is_div k xs] = every_Fn_vs_NONE xs) /\
  (contains_App_SOME max_app [compile_trunc_div t is_div k xs] =
   contains_App_SOME max_app xs) -/
theorem compile_trunc_div_props {t : backend_common.tra} {is_div : Prop} {k : Nat}
    {xs : List closLang.exp} {max_app : Nat} :
    closProps.set_globals (compile_trunc_div t is_div k xs) = closProps.elist_globals xs ∧
    (closProps.esgc_free (compile_trunc_div t is_div k xs) ↔ EVERY closProps.esgc_free xs) ∧
    (closProps.no_mti (compile_trunc_div t is_div k xs) ↔ EVERY closProps.no_mti xs) ∧
    (closProps.every_Fn_vs_NONE [compile_trunc_div t is_div k xs] ↔
      closProps.every_Fn_vs_NONE xs) ∧
    (closProps.contains_App_SOME max_app [compile_trunc_div t is_div k xs] ↔
      closProps.contains_App_SOME max_app xs) := by
  by_cases h : is_div <;>
    simp [compile_trunc_div,h,compile_quot,compile_rem,compile_sign_differs,closProps.set_globals, closProps.elist_globals, closProps.op_gbag, bag_zero,
    closProps.esgc_free, closProps.no_mti, closProps.every_Fn_vs_NONE, closProps.contains_App_SOME, every_iff]

/- HOL4: set_globals (compile_scan t neq xs) = elist_globals xs ∧
  (esgc_free (compile_scan t neq xs) = EVERY esgc_free xs) ∧
  (no_mti (compile_scan t neq xs) = EVERY no_mti xs) ∧
  (every_Fn_vs_NONE [compile_scan t neq xs] = every_Fn_vs_NONE xs) ∧
  (contains_App_SOME max_app [compile_scan t neq xs] =
   contains_App_SOME max_app xs) -/
theorem compile_scan_props {t : backend_common.tra} {neq : Prop} {xs : List closLang.exp}
    {max_app : Nat} :
    closProps.set_globals (compile_scan t neq xs) = closProps.elist_globals xs ∧
    (closProps.esgc_free (compile_scan t neq xs) ↔ EVERY closProps.esgc_free xs) ∧
    (closProps.no_mti (compile_scan t neq xs) ↔ EVERY closProps.no_mti xs) ∧
    (closProps.every_Fn_vs_NONE [compile_scan t neq xs] ↔ closProps.every_Fn_vs_NONE xs) ∧
    (closProps.contains_App_SOME max_app [compile_scan t neq xs] ↔
      closProps.contains_App_SOME max_app xs) := by
  simp [compile_scan,closProps.set_globals, closProps.elist_globals, closProps.op_gbag, bag_zero,
    closProps.esgc_free, closProps.no_mti, closProps.every_Fn_vs_NONE, closProps.contains_App_SOME, every_iff]

/- HOL4: ∀m e. EVERY no_Mat e ==>
  closProps$elist_globals (compile m e) = BAG_IMAGE SUC (flatProps$elist_globals e) -/
end flat_to_closProof

namespace Aux.M9PartC
open HOL flat_to_clos flat_to_closProof

theorem bag_swap (a b : bag Nat) : BAG_UNION a b = BAG_UNION b a := by
  funext x; exact Nat.add_comm _ _

theorem image_one (n : Nat) :
    BAG_IMAGE Nat.succ (BAG_INSERT n EMPTY_BAG) = BAG_INSERT (n+1) EMPTY_BAG := by
  funext x; cases x <;> simp [image_at,BAG_INSERT,EMPTY_BAG]

theorem flat_append (xs ys : List flatLang.exp) :
    flatProps.elist_globals (xs ++ ys) =
      BAG_UNION (flatProps.elist_globals xs) (flatProps.elist_globals ys) := by
  induction xs with
  | nil => simp [flatProps.elist_globals,bag_zero]
  | cons x xs ih =>
    simp only [List.cons_append,flatProps.elist_globals,ih]
    funext n; simp [BAG_UNION,Nat.add_assoc]

theorem flat_rev (xs : List flatLang.exp) :
    flatProps.elist_globals (REVERSE xs) = flatProps.elist_globals xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [REVERSE,List.reverse_cons,flat_append,flatProps.elist_globals,bag_zero_right] at ih ⊢
    rw [ih,bag_swap]

section
attribute [local simp] closProps.set_globals closProps.elist_globals closProps.op_gbag
  closProps.esgc_free closProps.no_mti closProps.every_Fn_vs_NONE closProps.contains_App_SOME
  flatProps.op_gbag bag_zero bag_zero_right image_empty image_one every_iff

set_option maxHeartbeats 4000000 in
theorem op_props (ma : Nat) (hm : 0 < ma) (t : backend_common.tra) (op : flatLang.op)
    (xs : List closLang.exp) :
    closProps.set_globals (compile_op t op xs) =
      BAG_UNION (closProps.elist_globals xs) (BAG_IMAGE Nat.succ (flatProps.op_gbag op)) ∧
    (closProps.esgc_free (compile_op t op xs) ↔ EVERY closProps.esgc_free xs) ∧
    (closProps.no_mti (compile_op t op xs) ↔ EVERY closProps.no_mti xs) ∧
    (closProps.every_Fn_vs_NONE [compile_op t op xs] ↔ closProps.every_Fn_vs_NONE xs) ∧
    (closProps.contains_App_SOME ma [compile_op t op xs] ↔ closProps.contains_App_SOME ma xs) := by
  have sh := fun ws sh => compile_shift_props (tra := t) (sz := ws) (sh := sh) (xs := xs) (max_app := ma)
  have div := fun b k => compile_trunc_div_props (t := t) (is_div := b) (k := k) (xs := xs) (max_app := ma)
  have small := fun a => compile_smallnum_div_props (t := t) (op := a) (xs := xs) (max_app := ma)
  have scan := fun b => compile_scan_props (t := t) (neq := b) (xs := xs) (max_app := ma)
  have copy := fun b c => CopyWord_checked_props (trace := t) (source_array := b) (alloc_new := c) (max_app := ma)
  unfold compile_op
  split
  all_goals try solve | simp [scan,copy,bag_swap]
  all_goals try solve | simp [CopyByteStr,CopyByteAw8]
  all_goals try solve | exact bag_swap _ _
  all_goals try solve | rename_i th; cases th <;> simp [Nat.not_lt.mpr hm]
  all_goals try solve | unfold arg1; split <;> simp
  all_goals try solve | unfold arg2; split <;> simp [IS_SOME,Nat.not_lt.mpr hm,bag_swap,and_comm,or_comm]
  all_goals try simp only [compile_arith,compile_unsafe_index,compile_smallnum_arith,
    compile_smallnum_test]
  all_goals repeat' first | (solve | simp [sh,div,small]) | split
  all_goals simp [sh,div,small,scan,copy]
end

end Aux.M9PartC

namespace flat_to_closProof
open HOL misc backend_common flat_to_clos
open mlstring (mlstring explode)
open flatLang (encode_ctor_tag)
open flatProps (no_Mat no_Mat_decs)
open backendProps (pure_co pure_cc)
open clos_interp (clos_interpreter)
open Aux.M9PartC

theorem compile_set_globals :
    ∀ (m : List (Option mlstring)) (e : List flatLang.exp),
      EVERY no_Mat e →
      closProps.elist_globals (compile m e) = BAG_IMAGE Nat.succ (flatProps.elist_globals e) := by
  have single {m : List (Option mlstring)} {e : flatLang.exp}
      (ih : EVERY no_Mat [e] → closProps.elist_globals (compile m [e]) =
        BAG_IMAGE Nat.succ (flatProps.elist_globals [e])) (h : no_Mat e) :
      closProps.set_globals (HD (compile m [e])) =
        BAG_IMAGE Nat.succ (flatProps.set_globals e) := by
    have eq := ih (by simp [EVERY,h])
    rw [← HD_compile] at eq
    simpa [closProps.elist_globals,flatProps.elist_globals,bag_zero_right] using eq
  intro m es
  induction m,es using compile.induct with
  | case1 => simp [compile,closProps.elist_globals,flatProps.elist_globals,image_empty]
  | case2 m x y xs ih2 ih1 =>
    intro h
    have hh := h
    rw [EVERY] at hh
    rw [compile, globals_append,ih2 (by simp [EVERY,hh.1]),ih1 hh.2]
    rw [← image_union,← flat_append]; rfl
  | case3 m t e ih | case9 m t _ e ih | case16 m t e ih =>
    intro h
    simp [EVERY,no_Mat] at h
    simp [compile,closProps.elist_globals,flatProps.elist_globals,flatProps.set_globals,
      closProps.set_globals,bag_zero,bag_zero_right,single ih h]
  | case4 m t l =>
    cases l <;> simp [compile,compile_lit,closProps.elist_globals,flatProps.elist_globals,
      flatProps.set_globals,closProps.set_globals,closProps.op_gbag,bag_zero,image_empty]
  | case5 =>
    simp [compile,closProps.elist_globals,flatProps.elist_globals,flatProps.set_globals,
      closProps.set_globals,bag_zero,image_empty]
  | case6 m t n es ih =>
    intro h
    simp [every_iff,no_Mat] at h
    simp only [List.unattach_reverse,List.unattach_attach] at ih
    have eq := ih (by simpa [every_iff] using h)
    rw [show es.reverse = REVERSE es from rfl, flat_rev] at eq
    rcases n with _ | ⟨a,b⟩ <;> simp [compile,closProps.elist_globals,flatProps.elist_globals,
      flatProps.set_globals,set_globals_SmartCons,bag_zero_right,eq]
  | case7 m t op es x hx ih =>
    intro h
    rw [compile]
    split <;> rename_i he <;> rw [hx] at he <;> cases he
    rcases dest_nop_thm.mp hx with ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ <;>
      simp [EVERY,no_Mat] at h <;>
      simpa [flatProps.elist_globals,flatProps.set_globals,flatProps.op_gbag,bag_zero_right] using
        ih (by simp [EVERY,h])
  | case8 m t op es hx ih =>
    intro h
    rw [compile]
    split <;> rename_i he <;> rw [hx] at he <;> cases he
    simp [every_iff,no_Mat] at h
    simp only [List.unattach_reverse,List.unattach_attach] at ih
    have eq := ih (by simpa [every_iff] using h)
    rw [show es.reverse = REVERSE es from rfl, flat_rev] at eq
    simp [closProps.elist_globals,flatProps.elist_globals,flatProps.set_globals,
      (op_props 1 (by decide) t op _).1,bag_zero_right,image_union,eq]
  | case10 m t x y z ix iy iz =>
    intro h
    simp [EVERY,no_Mat] at h
    simp [compile,closProps.elist_globals,flatProps.elist_globals,flatProps.set_globals,
      closProps.set_globals,bag_zero_right,image_union,single ix h.1,single iy h.2.1,single iz h.2.2]
  | case11 m t vo x y ix iy =>
    intro h
    simp [EVERY,no_Mat] at h
    have eq := ix (by simp [EVERY,h.1])
    simp [compile,closProps.elist_globals,flatProps.elist_globals,flatProps.set_globals,
      closProps.set_globals,bag_zero_right,image_union,single iy h.2,eq,bag_zero]
    exact bag_swap _ _
  | case12 => simp [EVERY,no_Mat]
  | case13 m t e pes v x hx ie ix =>
    intro h
    rw [compile]
    split <;> rename_i he <;> rw [hx] at he <;> cases he
    obtain rfl := dest_pat_thm.mp hx
    simp [EVERY,no_Mat] at h
    simp [compile,closProps.elist_globals,flatProps.elist_globals,flatProps.set_globals,
      closProps.set_globals,bag_zero_right,image_union,single ie h.1,single ix h.2, MAP]
  | case14 m t e pes hx ih =>
    intro h
    rw [EVERY] at h
    have hn := h.1
    unfold no_Mat at hn
    split at hn <;> simp_all [dest_pat]
  | case15 m t fs e newm ifs ie =>
    intro h
    simp only [EVERY,no_Mat,and_true] at h
    have eq (gs : List (ast.varN × ast.varN × flatLang.exp)) (sub : ∀ q ∈ gs, q ∈ fs) :
        closProps.elist_globals (MAP (fun q => HD (compile (some q.2.1 :: newm) [q.2.2])) gs) =
        BAG_IMAGE Nat.succ (flatProps.elist_globals (MAP (Prod.snd ∘ Prod.snd) gs)) := by
      induction gs with
      | nil => simp [MAP,closProps.elist_globals,flatProps.elist_globals,image_empty]
      | cons q gs ih =>
        have hq := sub q List.mem_cons_self
        simp only [MAP,List.map_cons,Function.comp_apply,closProps.elist_globals,
          flatProps.elist_globals,image_union]
        rw [single (ifs q hq) (h.1 q hq),ih (fun p hp => sub p (List.mem_cons_of_mem _ hp))]
    have eg := eq fs (fun _ h => h)
    have ee := single ie h.2
    have nm : newm = fs.map (fun n => some n.1) ++ m := by
      dsimp only [newm]
      have map_eq : fs.attach.map (fun x => some x.val.1) = fs.map (fun n => some n.1) := by
        change (fs.attach.map (fun n => some (Subtype.val n).1)) = _
        conv => rhs; rw [← (show fs.attach.unattach = fs from List.unattach_attach)]
        simp only [List.unattach,List.map_map,Function.comp_def]
      simpa only [map_eq]
    simp [nm,MAP,Function.comp_def] at eg ee
    simp [compile,closProps.elist_globals,flatProps.elist_globals,flatProps.set_globals,
      closProps.set_globals,bag_zero_right,image_union,MAP,Function.comp_def,eg,ee]

/- HOL4: flat_to_clos$compile m exps = exps' /\
  EVERY no_Mat exps ==>
  closProps$elist_globals exps' = BAG_IMAGE SUC (flatProps$elist_globals exps) -/
theorem compile_eq_set_globals {m : List (Option mlstring)} {exps : List flatLang.exp}
    {exps' : List closLang.exp} :
    compile m exps = exps' ∧ EVERY no_Mat exps →
    closProps.elist_globals exps' = BAG_IMAGE Nat.succ (flatProps.elist_globals exps) := by
  rintro ⟨rfl,h⟩; exact compile_set_globals _ _ h

/- HOL4: ∀decs. no_Mat_decs decs ==>
  closProps$elist_globals (compile_decs decs) =
  BAG_IMAGE SUC (flatProps$elist_globals decs) -/
theorem compile_decs_set_globals :
    ∀ decs : List flatLang.exp,
      no_Mat_decs decs →
      closProps.elist_globals (compile_decs decs) =
        BAG_IMAGE Nat.succ (flatProps.elist_globals decs) := by
  intro decs h
  rw [compile_decs_eq]
  exact compile_set_globals _ _ ((no_mat_every _).mp h)

/- HOL4: ∀decs. no_Mat_decs decs ==>
  closProps$elist_globals (compile_prog decs) =
  {|0|} ⊎ BAG_IMAGE SUC (flatProps$elist_globals decs) -/
theorem compile_prog_set_globals :
    ∀ decs : List flatLang.exp,
      no_Mat_decs decs →
      closProps.elist_globals (compile_prog decs) =
        BAG_UNION (BAG_INSERT 0 EMPTY_BAG) (BAG_IMAGE Nat.succ (flatProps.elist_globals decs)) := by
 
  intro decs h
  rw [compile_prog,clos_interp.attach_interpreter,closProps.elist_globals,compile_decs_set_globals _ h]
  by_cases hb : closLang.has_install_list (compile_decs decs) <;>
    simp [clos_interp.compile_init,clos_interpreter,clos_interp.clos_interpreter_body,
    clos_interp.clos_interp_el,clos_interp.clos_interp_rev,hb,closProps.elist_globals,closProps.set_globals,closProps.op_gbag,
      MAP,bag_zero,bag_zero_right]

/- HOL4: !m e. EVERY flatProps$esgc_free e /\ EVERY no_Mat e ==>
    EVERY closProps$esgc_free (flat_to_clos$compile m e) -/
theorem compile_esgc_free :
    ∀ (m : List (Option mlstring)) (e : List flatLang.exp),
      EVERY flatProps.esgc_free e ∧ EVERY no_Mat e →
      EVERY closProps.esgc_free (compile m e) := by
  have empty (m : List (Option mlstring)) (e : flatLang.exp)
      (h : flatProps.set_globals e = EMPTY_BAG) (n : no_Mat e) :
      closProps.set_globals (HD (compile m [e])) = EMPTY_BAG := by
    have eq := compile_set_globals m [e] (by simp [EVERY,n])
    rw [← HD_compile] at eq
    simpa [closProps.elist_globals,flatProps.elist_globals,h,bag_zero_right,image_empty] using eq
  have member (xs : List flatLang.exp) (h : flatProps.elist_globals xs = EMPTY_BAG)
      (x : flatLang.exp) (hx : x ∈ xs) : flatProps.set_globals x = EMPTY_BAG := by
    induction xs with
    | nil => simp at hx
    | cons y ys ih =>
      rw [flatProps.elist_globals] at h
      have hn (n : Nat) := congrFun h n
      simp only [BAG_UNION,EMPTY_BAG] at hn
      rcases List.mem_cons.mp hx with rfl | hx
      · funext n; exact (Nat.add_eq_zero_iff.mp (hn n)).1
      · exact ih (funext fun n => (Nat.add_eq_zero_iff.mp (hn n)).2) hx
  have single {m : List (Option mlstring)} {e : flatLang.exp}
      (ih : EVERY flatProps.esgc_free [e] ∧ EVERY no_Mat [e] →
        EVERY closProps.esgc_free (compile m [e]))
      (h : flatProps.esgc_free e) (n : no_Mat e) :
      closProps.esgc_free (HD (compile m [e])) := by
    have he := ih (by simp [EVERY,h,n])
    rw [← HD_compile,EVERY] at he
    exact he.1
  intro m es
  induction m,es using compile.induct with
  | case1 => simp [compile,EVERY]
  | case2 m x y xs ih2 ih1 =>
    rintro ⟨a,b⟩
    rw [EVERY] at a b
    rw [compile,every_append]
    exact ⟨ih2 ⟨by simp [EVERY,a.1],by simp [EVERY,b.1]⟩,ih1 ⟨a.2,b.2⟩⟩
  | case3 m t e ih | case16 m t e ih =>
    intro h
    simp [EVERY,no_Mat,flatProps.esgc_free] at h
    simp [compile,EVERY,closProps.esgc_free,single ih h.1 h.2]
  | case4 m t l => cases l <;> simp [compile,compile_lit,EVERY,closProps.esgc_free]
  | case5 | case12 => simp [compile,EVERY,closProps.esgc_free]
  | case6 m t n es ih =>
    intro h
    simp [every_iff,no_Mat,flatProps.esgc_free] at h
    simp only [List.unattach_reverse,List.unattach_attach] at ih
    have he := ih (by simpa [every_iff] using h)
    rcases n with _ | ⟨a,b⟩ <;> simp [compile,EVERY,esgc_free_SmartCons,he]
  | case7 m t op es x hx ih =>
    intro h
    rw [compile]
    split <;> rename_i he <;> rw [hx] at he <;> cases he
    apply ih
    rcases dest_nop_thm.mp hx with ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ <;>
      simpa [EVERY,no_Mat,flatProps.esgc_free] using h
  | case8 m t op es hx ih =>
    intro h
    rw [compile]
    split <;> rename_i he <;> rw [hx] at he <;> cases he
    simp [every_iff,no_Mat,flatProps.esgc_free] at h
    simp only [List.unattach_reverse,List.unattach_attach] at ih
    rw [EVERY]
    exact ⟨(op_props 1 (by decide) t op _).2.1.mpr (ih (by simpa [every_iff] using h)), trivial⟩
  | case9 m t v e ih =>
    intro h
    simp [EVERY,no_Mat,flatProps.esgc_free] at h
    simp [compile,EVERY,closProps.esgc_free,empty _ e h.1 h.2]
  | case10 m t x y z ix iy iz =>
    rintro ⟨h,n⟩
    simp [EVERY,no_Mat,flatProps.esgc_free] at h n
    simp [compile,EVERY,closProps.esgc_free,single ix h.1 n.1,
      single iy h.2.1 n.2.1,single iz h.2.2 n.2.2]
  | case11 m t vo x y ix iy =>
    rintro ⟨h,n⟩
    simp [EVERY,no_Mat,flatProps.esgc_free] at h n
    simp [compile,EVERY,closProps.esgc_free,single iy h.2 n.2]
    exact every_iff.mp (ix (by simp [EVERY,h.1,n.1]))
  | case13 m t e pes v x hx ie ix =>
    rintro ⟨h,n⟩
    rw [compile]
    split <;> rename_i he <;> rw [hx] at he <;> cases he
    obtain rfl := dest_pat_thm.mp hx
    simp [EVERY,no_Mat,flatProps.esgc_free] at h n
    simp [EVERY,closProps.esgc_free,single ie h.1 n.1,single ix h.2 n.2]
  | case14 m t e pes hx ih =>
    rintro ⟨_,h⟩
    rw [EVERY] at h
    have hn := h.1
    unfold no_Mat at hn
    split at hn <;> simp_all [dest_pat]
  | case15 m t fs e newm ifs ie =>
    rintro ⟨h,n⟩
    simp only [EVERY,no_Mat,flatProps.esgc_free,and_true] at h n
    have ee := single ie h.1 n.2
    have nm : newm = fs.map (fun n => some n.1) ++ m := by
      dsimp only [newm]
      have map_eq : fs.attach.map (fun x => some x.val.1) = fs.map (fun n => some n.1) := by
        change (fs.attach.map (fun n => some (Subtype.val n).1)) = _
        conv => rhs; rw [← (show fs.attach.unattach = fs from List.unattach_attach)]
        simp only [List.unattach,List.map_map,Function.comp_def]
      simpa only [map_eq]
    rw [nm] at ee
    rw [compile,EVERY,closProps.esgc_free]
    refine ⟨⟨(elist_globals_empty _).mpr ?_,ee⟩,trivial⟩
    intro y hy
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
    exact empty _ _ (member _ h.2 _ (List.mem_map_of_mem hq)) (n.1 q hq)

/- HOL4: !decs. EVERY (flatProps$esgc_free) decs /\
  no_Mat_decs decs ==>
  EVERY closProps$esgc_free (compile_decs decs) -/
theorem compile_decs_esgc_free :
    ∀ decs : List flatLang.exp,
      EVERY flatProps.esgc_free decs ∧ no_Mat_decs decs →
      EVERY closProps.esgc_free (compile_decs decs) := by
  rintro decs ⟨he,h⟩
  rw [compile_decs_eq]
  exact compile_esgc_free _ _ ⟨he,(no_mat_every _).mp h⟩

/- HOL4: !decs. EVERY (flatProps$esgc_free) decs /\
  no_Mat_decs decs ==>
  EVERY closProps$esgc_free (compile_prog decs) -/
theorem compile_prog_esgc_free :
    ∀ decs : List flatLang.exp,
      EVERY flatProps.esgc_free decs ∧ no_Mat_decs decs →
      EVERY closProps.esgc_free (compile_prog decs) := by
  intro decs h
  rw [compile_prog,clos_interp.attach_interpreter,EVERY]
  refine ⟨?_,compile_decs_esgc_free decs h⟩
  by_cases hb : closLang.has_install_list (compile_decs decs) <;>
    simp [clos_interp.compile_init,clos_interpreter,clos_interp.clos_interpreter_body,
    clos_interp.clos_interp_el,clos_interp.clos_interp_rev,hb,closProps.esgc_free,closProps.elist_globals,closProps.set_globals,
      closProps.op_gbag,MAP,bag_zero]

/- HOL4: contains_App_SOME max_app [SmartCons t tag xs] =
  contains_App_SOME max_app xs -/
theorem contains_App_SOME_SmartCons {max_app : Nat} {t : backend_common.tra} {tag : Nat}
    {xs : List closLang.exp} :
    closProps.contains_App_SOME max_app [SmartCons t tag xs] ↔
      closProps.contains_App_SOME max_app xs := by
  unfold SmartCons
  split
  · cases xs <;> simp_all [NULL,closProps.contains_App_SOME]
  · split
    · simp [closProps.contains_App_SOME]
    · rename_i cs h
      have hp := (constants_props max_app h).2.2.2.2
      simp [closProps.contains_App_SOME,hp]

/- HOL4: every_Fn_vs_NONE [SmartCons t tag xs] =
  every_Fn_vs_NONE xs -/
theorem every_Fn_vs_NONE_SmartCons {t : backend_common.tra} {tag : Nat}
    {xs : List closLang.exp} :
    closProps.every_Fn_vs_NONE [SmartCons t tag xs] ↔ closProps.every_Fn_vs_NONE xs := by
  unfold SmartCons
  split
  · cases xs <;> simp_all [NULL,closProps.every_Fn_vs_NONE]
  · split
    · simp [closProps.every_Fn_vs_NONE]
    · rename_i cs h
      have hp := (constants_props 1 h).2.2.2.1
      simp [closProps.every_Fn_vs_NONE,hp]

/- HOL4: no_mti (SmartCons t tag xs) = EVERY no_mti xs -/
theorem no_mti_SmartCons {t : backend_common.tra} {tag : Nat} {xs : List closLang.exp} :
    closProps.no_mti (SmartCons t tag xs) ↔ EVERY closProps.no_mti xs := by
  unfold SmartCons
  split
  · cases xs <;> simp_all [NULL,closProps.no_mti, EVERY]
  · split
    · simp [closProps.no_mti, every_iff]
    · rename_i cs h
      have hp := (constants_props 1 h).2.2.1
      simp [closProps.no_mti,hp]

/- HOL4: 0 < max_app ⇒ ∀m e.
    ¬closProps$contains_App_SOME max_app (compile m e) /\
    EVERY closProps$no_mti (compile m e) /\
    closProps$every_Fn_vs_NONE (compile m e) -/
section
attribute [local simp] closProps.contains_App_SOME closProps.no_mti closProps.every_Fn_vs_NONE EVERY

theorem compile_syntactic_props {max_app : Nat} :
    0 < max_app →
    ∀ (m : List (Option mlstring)) (e : List flatLang.exp),
      ¬ closProps.contains_App_SOME max_app (compile m e) ∧
      EVERY closProps.no_mti (compile m e) ∧
      closProps.every_Fn_vs_NONE (compile m e) := by
  intro hm m es
  have single {m : List (Option mlstring)} {e : flatLang.exp}
      (ih : ¬closProps.contains_App_SOME max_app (compile m [e]) ∧
        EVERY closProps.no_mti (compile m [e]) ∧ closProps.every_Fn_vs_NONE (compile m [e])) :
      ¬closProps.contains_App_SOME max_app [HD (compile m [e])] ∧
        closProps.no_mti (HD (compile m [e])) ∧
        closProps.every_Fn_vs_NONE [HD (compile m [e])] := by
    rw [← HD_compile] at ih
    simpa only [EVERY,and_true] using ih
  induction m,es using compile.induct with
  | case1 => simp [compile]
  | case2 m x y xs ih2 ih1 =>
    rw [compile,contains_App_SOME_APPEND,every_append,fn_append]
    exact ⟨not_or.mpr ⟨ih2.1,ih1.1⟩,⟨ih2.2.1,ih1.2.1⟩,ih2.2.2,ih1.2.2⟩
  | case3 m t e ih | case9 m t _ e ih | case16 m t e ih =>
    obtain ⟨a,b,c⟩ := single ih
    simp [compile,a,b,c,IS_NONE]
  | case4 m t l => cases l <;> simp [compile,compile_lit]
  | case5 | case12 => simp [compile]
  | case6 m t n es ih =>
    simp only [List.unattach_reverse,List.unattach_attach] at ih
    rcases n with _ | ⟨a,b⟩ <;> simp [compile,contains_App_SOME_SmartCons,
      no_mti_SmartCons,every_Fn_vs_NONE_SmartCons,ih.1,ih.2.1,ih.2.2]
  | case7 m t _ es x hx ih | case14 m t x es hx ih =>
    rw [compile]
    split <;> rename_i he <;> rw [hx] at he <;> cases he
    exact ih
  | case8 m t op es hx ih =>
    rw [compile]
    split <;> rename_i he <;> rw [hx] at he <;> cases he
    simp only [List.unattach_reverse,List.unattach_attach] at ih
    obtain ⟨_,_,hn,hf,ha⟩ := op_props max_app hm t op (compile m (REVERSE es))
    exact ⟨fun h => ih.1 (ha.mp h), by rw [EVERY]; exact ⟨hn.mpr ih.2.1,trivial⟩,hf.mpr ih.2.2⟩
  | case10 m t x y z ix iy iz =>
    obtain ⟨a,b,c⟩ := single ix
    obtain ⟨d,e,f⟩ := single iy
    obtain ⟨g,i,j⟩ := single iz
    simp [compile,a,b,c,d,e,f,g,i,j]
  | case11 m t vo x y ix iy =>
    obtain ⟨d,e,f⟩ := single iy
    simp [compile,ix.1,ix.2.2,d,e,f]
    exact every_iff.mp ix.2.1
  | case13 m t e pes v x hx ie ix =>
    rw [compile]
    split <;> rename_i he <;> rw [hx] at he <;> cases he
    obtain ⟨a,b,c⟩ := single ie
    obtain ⟨d,e,f⟩ := single ix
    simp [a,b,c,d,e,f]
  | case15 m t fs e newm ifs ie =>
    let body := fun q : ast.varN × ast.varN × flatLang.exp =>
      HD (compile (some q.2.1 :: newm) [q.2.2])
    have aux (gs : List (ast.varN × ast.varN × flatLang.exp)) (sub : ∀ q ∈ gs, q ∈ fs) :
        ¬closProps.contains_App_SOME max_app (gs.map body) ∧
        closProps.every_Fn_vs_NONE (gs.map body) := by
      induction gs with
      | nil => simp
      | cons q gs ih =>
        rw [List.map_cons,← List.singleton_append,contains_App_SOME_APPEND,fn_append]
        have h := single (ifs q (sub q List.mem_cons_self))
        have i := ih (fun p hp => sub p (List.mem_cons_of_mem _ hp))
        exact ⟨not_or.mpr ⟨h.1,i.1⟩,h.2.2,i.2⟩
    have j : ∀ q ∈ fs, closProps.no_mti (body q) := fun q h => (single (ifs q h)).2.1
    obtain ⟨a,b⟩ := aux fs (fun _ h => h)
    obtain ⟨c,d,f⟩ := single ie
    have nm : newm = fs.map (fun n => some n.1) ++ m := by
      dsimp only [newm]
      have map_eq : fs.attach.map (fun x => some x.val.1) = fs.map (fun n => some n.1) := by
        change (fs.attach.map (fun n => some (Subtype.val n).1)) = _
        conv => rhs; rw [← (show fs.attach.unattach = fs from List.unattach_attach)]
        simp only [List.unattach,List.map_map,Function.comp_def]
      simpa only [map_eq]
    simp [nm,body,MAP] at a b c d f j
    simp [compile,MAP,Function.comp_def,IS_NONE,a,b,c,d,f]
    grind

end

/- HOL4: !decs. EVERY closProps$no_mti (compile_decs decs) /\
    closProps$every_Fn_vs_NONE (compile_decs decs) /\
    (0 < max_app ==> ¬closProps$contains_App_SOME max_app (compile_decs decs)) -/
theorem compile_decs_syntactic_props {max_app : Nat} :
    ∀ decs : List flatLang.exp,
      EVERY closProps.no_mti (compile_decs decs) ∧
      closProps.every_Fn_vs_NONE (compile_decs decs) ∧
      (0 < max_app → ¬ closProps.contains_App_SOME max_app (compile_decs decs)) := by
  intro decs
  rw [compile_decs_eq]
  exact ⟨(compile_syntactic_props (max_app := 1) (by decide) [] decs).2.1,
    (compile_syntactic_props (max_app := 1) (by decide) [] decs).2.2,
    fun h => (compile_syntactic_props h [] decs).1⟩

/- HOL4: 0 < max_app ⇒ ¬contains_App_SOME max_app [compile_init b] -/
theorem contains_App_SOME_compile_init {max_app : Nat} {b : Prop} :
    0 < max_app → ¬ closProps.contains_App_SOME max_app [clos_interp.compile_init b] := by
  intro h
  by_cases hb : b <;> simp [clos_interp.compile_init,clos_interpreter,clos_interp.clos_interpreter_body,
    clos_interp.clos_interp_el,clos_interp.clos_interp_rev,hb,
    closProps.contains_App_SOME,IS_SOME,MAP,Nat.not_lt.mpr h]

/- HOL4: no_mti (compile_init b) -/
theorem no_mti_compile_init {b : Prop} : closProps.no_mti (clos_interp.compile_init b) := by
  by_cases hb : b <;> simp [clos_interp.compile_init,clos_interpreter,clos_interp.clos_interpreter_body,
    clos_interp.clos_interp_el,clos_interp.clos_interp_rev,hb,closProps.no_mti]

/- HOL4: every_Fn_vs_NONE [compile_init b] -/
theorem every_Fn_vs_NONE_compile_init {b : Prop} :
    closProps.every_Fn_vs_NONE [clos_interp.compile_init b] := by
  by_cases hb : b <;> simp [clos_interp.compile_init,clos_interpreter,clos_interp.clos_interpreter_body,
    clos_interp.clos_interp_el,clos_interp.clos_interp_rev,hb,closProps.every_Fn_vs_NONE,IS_NONE,MAP]

/- HOL4: 1 ≤ max_app ⇒
  contains_App_SOME max_app [compile_init b] = F

Second theorem of the source with the name `contains_App_SOME_compile_init`. -/
theorem contains_App_SOME_compile_init_second {max_app : Nat} {b : Prop} :
    1 ≤ max_app →
    (closProps.contains_App_SOME max_app [clos_interp.compile_init b] ↔ False) := by
  intro h; exact iff_false_intro (contains_App_SOME_compile_init h)

/- HOL4: !decs. EVERY closProps$no_mti (compile_prog decs) /\
    closProps$every_Fn_vs_NONE (compile_prog decs) /\
    (0 < max_app ==> ¬closProps$contains_App_SOME max_app (compile_prog decs)) -/
theorem compile_prog_syntactic_props {max_app : Nat} :
    ∀ decs : List flatLang.exp,
      EVERY closProps.no_mti (compile_prog decs) ∧
      closProps.every_Fn_vs_NONE (compile_prog decs) ∧
      (0 < max_app → ¬ closProps.contains_App_SOME max_app (compile_prog decs)) := by
  intro decs
  obtain ⟨hm,hf,ha⟩ := compile_decs_syntactic_props (max_app := max_app) decs
  unfold compile_prog clos_interp.attach_interpreter
  rw [← List.singleton_append, every_append, fn_append,contains_App_SOME_APPEND]
  exact ⟨⟨by simp [EVERY,no_mti_compile_init],hm⟩,
    ⟨every_Fn_vs_NONE_compile_init,hf⟩,fun h => not_or.mpr ⟨contains_App_SOME_compile_init h,ha h⟩⟩

/- HOL4: EVERY closProps$no_mti (FST (inc_compile_decs decs)) /\
  closProps$every_Fn_vs_NONE (FST (inc_compile_decs decs)) /\
  (0 < max_app ==> ¬closProps$contains_App_SOME max_app (FST (inc_compile_decs decs)))

The three uses of `inc_compile_decs` have independent element types for the second list, as in HOL4. -/
theorem FST_inc_compile_syntactic_props {α β γ : Type} {decs : List flatLang.exp}
    {max_app : Nat} :
    EVERY closProps.no_mti (inc_compile_decs (α := α) decs).1 ∧
    closProps.every_Fn_vs_NONE (inc_compile_decs (α := β) decs).1 ∧
    (0 < max_app →
      ¬ closProps.contains_App_SOME max_app (inc_compile_decs (α := γ) decs).1) := by
  obtain ⟨hm,hf,ha⟩ := compile_decs_syntactic_props (max_app := max_app) decs
  obtain ⟨hm',hf',ha'⟩ := compile_decs_syntactic_props (max_app := max_app) [.Con .None none []]
  simp only [inc_compile_decs]
  refine ⟨every_iff.mpr ?_,clos_interpProof.every_Fn_vs_NONE_insert_interp
    (fn_append.mpr ⟨hf,hf'⟩),fun h => clos_interpProof.contains_App_SOME_insert_interp ⟨?_,h⟩⟩
  · intro x hx
    exact clos_interpProof.insert_interp_no_mti hx (every_append.mpr ⟨hm,hm'⟩)
  · rw [contains_App_SOME_APPEND]
    exact not_or.mpr ⟨ha h,ha' h⟩

/- HOL4: ∀decs. no_Mat_decs decs ==>
  closProps$elist_globals (FST (inc_compile_decs decs)) =
  BAG_IMAGE SUC (flatProps$elist_globals decs) -/
theorem FST_inc_compile_set_globals {α : Type} :
    ∀ decs : List flatLang.exp,
      no_Mat_decs decs →
      closProps.elist_globals (inc_compile_decs (α := α) decs).1 =
        BAG_IMAGE Nat.succ (flatProps.elist_globals decs) := by
  intro decs h
  simp only [inc_compile_decs,clos_interpProof.elist_globals_insert_interp,
    globals_append,compile_decs_set_globals decs h]
  simp [compile_decs,compile,SmartCons,NULL,closProps.elist_globals,
    closProps.set_globals,closProps.op_gbag,bag_zero_right]

/- HOL4: EVERY (flatProps$esgc_free) decs /\
  no_Mat_decs decs ==>
  EVERY closProps$esgc_free (FST (inc_compile_decs decs)) -/
theorem FST_inc_compile_esgc_free {α : Type} {decs : List flatLang.exp} :
    EVERY flatProps.esgc_free decs ∧ no_Mat_decs decs →
    EVERY closProps.esgc_free (inc_compile_decs (α := α) decs).1 := by
  intro h
  simp only [inc_compile_decs,clos_interpProof.insert_interp_esgc_free,every_append]
  exact ⟨compile_decs_esgc_free decs h,compile_decs_esgc_free _ (by
    simp [flatProps.esgc_free,no_Mat_decs,no_Mat,EVERY])⟩

end flat_to_closProof
