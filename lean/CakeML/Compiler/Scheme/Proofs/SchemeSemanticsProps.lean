import CakeML.Prelude.M21LibraryB
import CakeML.Compiler.Scheme.Proofs.SchemeSemanticsPropsDefs
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Scheme.SchemeAst
import CakeML.Compiler.Scheme.SchemeSemantics
import CakeML.Hol4.Facts

noncomputable section
open Classical
set_option linter.unusedVariables false

open scoped Hol4
set_option maxHeartbeats 4000000
set_option Elab.async false  -- the commands keep notes about the proof they are in
hol4_ancestors mlstring scheme_ast scheme_semantics finite_map misc toto mllist alignment alist arithmetic blast bitstring bag byte combin container list pred_set rich_list llist option pair sorting relation comparison bit sptree words set_sep indexedLists string machine_ieee integer_word address path res_quan lprefix_lub mergesort
hol4_simps mllist.sort_MEM mllist.sort_LENGTH mllist.sort_set misc.append_thm misc.SmartAppend_def misc.append_SmartAppend misc.MAP_FST_I_PAIR_MAP misc.MAX_LIST_APPEND misc.MAX_LIST_SNOC misc.max3_def misc.domain_nat_set_from_list misc.find_index_ALL_DISTINCT_EL misc.EVERY2_RC_same misc.I_PERMUTES misc.FUN_FMAP_FAPPLY_FEMPTY_FAPPLY misc.LESS_1 misc.num_from_hex_string_num_to_hex_string misc.MAPi_ID misc.OPT_MMAP_SOME misc.CHR_w2n_n2w_ORD_simp misc.n2w_ORD_CHR_w2n_simp misc.FIELDS_NEQ_NIL misc.splitlines_nil misc.splitlines_eq_nil misc.plus_0_I misc.OPTION_MAP_I misc.is_subseq_refl misc.is_subseq_nil misc.EVEN_make_even misc.v2w_32_F misc.v2w_32_T misc.fmap_update_def scheme_semantics.mut_entry_def scheme_semantics.pair_entry_def scheme_ast.every_static_scope mlstring.strlen_def mlstring.strsub_def mlstring.concat_nil mlstring.explode_aux_def mlstring.explode_thm mlstring.explode_implode mlstring.implode_explode mlstring.explode_11 mlstring.LENGTH_explode mlstring.strlen_implode mlstring.substring_full mlstring.strcat_assoc mlstring.strcat_nil mlstring.mlstring_common_prefix mlstring.mlstring_common_char_prefix mlstring.mlstring_common_suffix mlstring.explode_strcat mlstring.strlen_strcat mlstring.explode_toString mlstring.strlen_toString mlstring.substring_0 mlstring.ALL_DISTINCT_MAP_implode mlstring.ALL_DISTINCT_MAP_explode mlstring.concat_sing mlstring.char_to_word8_def mlstring.word8_to_char_def

namespace scheme_semanticsProps
open HOL
open mlstring (implode mlstring)
open scheme_ast (cont exp prim static_scope val)
open scheme_semantics (allocate_list application e_or_v fresh_loc letinit letrec_preinit pair_entry sadd seqv sminus smul step store_entry terminating_state)

/- HOL4: finite_mapTheory.FEVERY_FEMPTY (helper) -/
theorem FEVERY_FEMPTY {α β : Type} [Nonempty β] (P : α × β → Prop) : FEVERY P FEMPTY := by
  intro x h; simp [FDOM, FEMPTY] at h

/- HOL4: finite_mapTheory.FEVERY_STRENGTHEN_THM, second conjunct (helper) -/
theorem FEVERY_STRENGTHEN_THM {α β : Type} [Nonempty β] (P : α × β → Prop) (f : fmap α β) (x : α) (y : β) :
    FEVERY P f ∧ P (x, y) → FEVERY P (FUPDATE f (x, y)) := by
  rintro ⟨h, hp⟩ k hk
  by_cases e : k = x
  · subst e; simpa [FAPPLY, FUPDATE] using hp
  · have hk' : FDOM f k := by simpa [FDOM, FUPDATE, e] using hk
    have a : FAPPLY (FUPDATE f (x, y)) k = FAPPLY f k := by simp [FAPPLY, FUPDATE, e]
    rw [a]; exact h k hk'

/- HOL4: ∀P Q f. (∀x. P x ⇒ Q x) ∧ FEVERY P f ⇒ FEVERY Q f -/
theorem FEVERY_MONO {α β : Type} [Nonempty α] [Nonempty β] (P : α × β → Prop) (Q : α × β → Prop) (f : fmap α β) :
    (∀ (x : α × β), P x → Q x) ∧ FEVERY P f → FEVERY Q f := by
  hol4 ⟨P Q f⟩ (rpt strip_tac
  \\ fs [FEVERY]
  \\ rpt strip_tac
  \\ first_x_assum irule
  \\ first_x_assum irule
  \\ simp_ [])

/- HOL4: ∀l P f. FEVERY P f ∧ EVERY P l ⇒ FEVERY P (f |++ l) -/
theorem FEVERY_LIST_STRENGTHEN_THM {α β : Type} [Nonempty α] [Nonempty β] (l : List (α × β)) (P : α × β → Prop) (f : fmap α β) :
    FEVERY P f ∧ EVERY P l → FEVERY P (FUPDATE_LIST f l) := by
  hol4 ⟨l P f⟩ (Induct
  \\ simp_ [FUPDATE_LIST]
  \\ simp_ [GSYM FUPDATE_LIST]
  \\ rpt strip_tac
  \\ first_x_assum irule
  \\ simp_ []
  \\ irule FEVERY_STRENGTHEN_THM
  \\ fs [EVERY])

/- HOL4: can_lookup_cases (helper) -/
theorem can_lookup_cases {α : Type} [Nonempty α] (env : fmap α Nat) (store : List store_entry) :
    can_lookup env store = FEVERY (fun (_, l) => ∃ v, l < LENGTH store ∧ EL l store = store_entry.Mut v) env := by
  exact propext ⟨fun h => by cases h; assumption, fun h => .rule1 _ _ h⟩

/- HOL4: listTheory.EL_LUPDATE (helper) -/
theorem EL_LUPDATE {α : Type} [Nonempty α] (e : α) (l : List α) (i j : Nat) :
    EL i (LUPDATE e j l) = if i = j ∧ j < l.length then e else EL i l := by
  induction l generalizing i j with
  | nil => cases j <;> simp [LUPDATE]
  | cons a l ih => cases j <;> cases i <;> simp_all [LUPDATE, EL, HD, TL]

/- HOL4: listTheory.EL_APPEND, first case (helper) -/
theorem EL_APPEND_lt {α : Type} [Nonempty α] (a b : List α) (n : Nat) (h : n < a.length) : EL n (a ++ b) = EL n a := by
  exact Hol4Facts.EL_APPEND1 n a b h

/- HOL4: valid_store_entry_cases (helper) -/
theorem valid_store_entry_cases (store : List store_entry) (a : store_entry) :
    valid_store_entry store a =
      (a = store_entry.Mut none ∨ (∃ v, a = store_entry.Mut (some v) ∧ valid_val store v) ∨
        ∃ v1 v2, a = store_entry.Pair (v1, v2) ∧ valid_val store v1 ∧ valid_val store v2) := by
  apply propext; constructor
  · intro h; cases h with
    | rule1 => exact Or.inl rfl
    | rule2 v h => exact Or.inr (Or.inl ⟨v, rfl, h⟩)
    | rule3 v1 v2 h => exact Or.inr (Or.inr ⟨v1, v2, rfl, h⟩)
  · rintro (rfl | ⟨v, rfl, h⟩ | ⟨v1, v2, rfl, h⟩)
    · exact .rule1 _
    · exact .rule2 _ _ h
    · exact .rule3 _ _ _ h

/- HOL4: valid_state_cases (helper) -/
theorem valid_state_cases (store : List store_entry) (ks : List (fmap mlstring Nat × cont)) (a : e_or_v) :
    valid_state store ks a =
      ((∃ v, a = e_or_v.Val v ∧ valid_val store v ∧ valid_cont store ks ∧ EVERY (valid_store_entry store) store) ∨
        (∃ env e, a = e_or_v.Exp env e ∧ static_scope (FDOM env) e ∧ valid_cont store ks ∧ can_lookup env store ∧
          EVERY (valid_store_entry store) store) ∨
        ∃ s, a = e_or_v.Exception s) := by
  apply propext; constructor
  · intro h; cases h with
    | rule1 v h => exact Or.inl ⟨v, rfl, h⟩
    | rule2 e env h => exact Or.inr (Or.inl ⟨env, e, rfl, h⟩)
    | rule3 s => exact Or.inr (Or.inr ⟨s, rfl⟩)
  · rintro (⟨v, rfl, h⟩ | ⟨env, e, rfl, h⟩ | ⟨s, rfl⟩)
    · exact .rule1 _ _ _ h
    · exact .rule2 _ _ _ _ h
    · exact .rule3 _ _ _

/- HOL4: ∀env store l v1 v2. store❲l❳ = Mut v1 ∧ can_lookup env store ⇒ can_lookup env store❲l ↦ Mut v2❳ -/
theorem can_lookup_LUPDATE_same {α : Type} [Nonempty α] (env : fmap α Nat) (store : List store_entry) (l : Nat) (v1 : Option val) (v2 : Option val) :
    EL l store = store_entry.Mut v1 ∧ can_lookup env store → can_lookup env (LUPDATE (store_entry.Mut v2) l store) := by
  hol4 ⟨env store l v1 v2⟩ (rpt strip_tac
  \\ gvs [can_lookup_cases]
  \\ irule FEVERY_MONO
  \\ pop_assum irule_at
  \\ Cases
  \\ rpt strip_tac
  \\ gvs [EL_LUPDATE]
  \\ CASE_TAC
  \\ gvs [])

/- HOL4: ∀store a0.
    valid_val store a0 ⇔
    (∃n. a0 = SNum n) ∨ (∃b. a0 = SBool b) ∨ (∃p. a0 = Prim p) ∨ (∃w. a0 = Wrong w) ∨
    (∃e env xs. a0 = Proc env xs NONE e ∧ static_scope (FDOM env ∪ set xs) e ∧ can_lookup env store) ∨
    (∃e env x xs. a0 = Proc env xs (SOME x) e ∧ static_scope (FDOM env ∪ set (x::xs)) e ∧ can_lookup env store) ∨
    (∃ks. a0 = Throw ks ∧ valid_cont store ks) ∨ (∃l v1 v2. a0 = PairP l ∧ l < LENGTH store ∧ store❲l❳ = Pair (v1,v2)) ∨
    a0 = Null -/
theorem valid_val_cases (store : List store_entry) (a0 : val) :
    valid_val store a0 =
      ((∃ n, a0 = val.SNum n) ∨
        (∃ b, a0 = val.SBool b) ∨
          (∃ p, a0 = val.Prim p) ∨
            (∃ w, a0 = val.Wrong w) ∨
              (∃ e env xs,
                  a0 = val.Proc env xs none e ∧
                    static_scope (UNION (FDOM env) (LIST_TO_SET xs)) e ∧ can_lookup env store) ∨
                (∃ e env x xs,
                    a0 = val.Proc env xs (some x) e ∧
                      static_scope (UNION (FDOM env) (LIST_TO_SET (x :: xs))) e ∧ can_lookup env store) ∨
                  (∃ ks, a0 = val.Throw ks ∧ valid_cont store ks) ∨
                    (∃ l v1 v2, a0 = val.PairP l ∧ l < LENGTH store ∧ EL l store = store_entry.Pair (v1, v2)) ∨
                      a0 = val.Null) := by
  apply propext; constructor
  · intro h; cases h with
    | rule1 n => exact Or.inl ⟨n, rfl⟩
    | rule2 b => exact Or.inr (Or.inl ⟨b, rfl⟩)
    | rule3 p => exact Or.inr (Or.inr (Or.inl ⟨p, rfl⟩))
    | rule4 w => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨w, rfl⟩)))
    | rule5 e env xs h => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, env, xs, rfl, h⟩))))
    | rule6 e env x xs h => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, env, x, xs, rfl, h⟩)))))
    | rule7 ks h => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ks, rfl, h⟩))))))
    | rule8 l v1 v2 h => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, v1, v2, rfl, h⟩)))))))
    | rule9 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
  · rintro (⟨n, rfl⟩ | ⟨b, rfl⟩ | ⟨p, rfl⟩ | ⟨w, rfl⟩ | ⟨e, env, xs, rfl, h⟩ | ⟨e, env, x, xs, rfl, h⟩ | ⟨ks, rfl, h⟩ |
      ⟨l, v1, v2, rfl, h⟩ | rfl)
    · exact .rule1 _ _
    · exact .rule2 _ _
    · exact .rule3 _ _
    · exact .rule4 _ _
    · exact .rule5 _ _ _ _ h
    · exact .rule6 _ _ _ _ _ h
    · exact .rule7 _ _ h
    · exact .rule8 _ _ _ _ h
    · exact .rule9 _

/- HOL4: ∀store a1.
    valid_cont store a1 ⇔
    a1 = [] ∨
    (∃env f ks t.
       a1 = (env,CondK t f)::ks ∧ static_scope (FDOM env) t ∧ static_scope (FDOM env) f ∧ valid_cont store ks ∧
       can_lookup env store) ∨
    (∃env es ks.
       a1 = (env,ApplyK NONE es)::ks ∧ EVERY (static_scope (FDOM env)) es ∧ valid_cont store ks ∧ can_lookup env store) ∨
    (∃env es fn ks vs.
       a1 = (env,ApplyK (SOME (fn,vs)) es)::ks ∧ valid_val store fn ∧ EVERY (valid_val store) vs ∧
       EVERY (static_scope (FDOM env)) es ∧ valid_cont store ks ∧ can_lookup env store) ∨
    (∃e env es ks.
       a1 = (env,BeginK es e)::ks ∧ EVERY (static_scope (FDOM env)) es ∧ static_scope (FDOM env) e ∧
       valid_cont store ks ∧ can_lookup env store) ∨
    (∃env ks x. a1 = (env,SetK x)::ks ∧ FDOM env x ∧ valid_cont store ks ∧ can_lookup env store) ∨
    ∃bs e env ks x xvs.
      a1 = (env,LetinitK xvs x bs e)::ks ∧ EVERY (FDOM env) (MAP FST xvs) ∧ EVERY (valid_val store) (MAP SND xvs) ∧
      FDOM env x ∧ EVERY (FDOM env) (MAP FST bs) ∧ EVERY (static_scope (FDOM env)) (MAP SND bs) ∧
      static_scope (FDOM env) e ∧ valid_cont store ks ∧ can_lookup env store -/
theorem valid_cont_cases (store : List store_entry) (a1 : List (fmap mlstring Nat × cont)) :
    valid_cont store a1 =
      (a1 = [] ∨
        (∃ env f ks t,
            a1 = (env, cont.CondK t f) :: ks ∧
              static_scope (FDOM env) t ∧ static_scope (FDOM env) f ∧ valid_cont store ks ∧ can_lookup env store) ∨
          (∃ env es ks,
              a1 = (env, cont.ApplyK none es) :: ks ∧
                EVERY (static_scope (FDOM env)) es ∧ valid_cont store ks ∧ can_lookup env store) ∨
            (∃ env es fn ks vs,
                a1 = (env, cont.ApplyK (some (fn, vs)) es) :: ks ∧
                  valid_val store fn ∧
                    EVERY (valid_val store) vs ∧
                      EVERY (static_scope (FDOM env)) es ∧ valid_cont store ks ∧ can_lookup env store) ∨
              (∃ e env es ks,
                  a1 = (env, cont.BeginK es e) :: ks ∧
                    EVERY (static_scope (FDOM env)) es ∧
                      static_scope (FDOM env) e ∧ valid_cont store ks ∧ can_lookup env store) ∨
                (∃ env ks x, a1 = (env, cont.SetK x) :: ks ∧ FDOM env x ∧ valid_cont store ks ∧ can_lookup env store) ∨
                  ∃ bs e env ks x xvs,
                    a1 = (env, cont.LetinitK xvs x bs e) :: ks ∧
                      EVERY (FDOM env) (MAP Prod.fst xvs) ∧
                        EVERY (valid_val store) (MAP Prod.snd xvs) ∧
                          FDOM env x ∧
                            EVERY (FDOM env) (MAP Prod.fst bs) ∧
                              EVERY (static_scope (FDOM env)) (MAP Prod.snd bs) ∧
                                static_scope (FDOM env) e ∧ valid_cont store ks ∧ can_lookup env store) := by
  have E : ∀ (P : val → Prop) (l : List val), EVERY P l = ∀ x, x ∈ l → P x := fun P l => Hol4Facts.EVERY_MEM P l
  apply propext; simp only [E]; constructor
  · intro h; cases h with
    | rule10 => exact Or.inl rfl
    | rule11 env f ks t a b c d => exact Or.inr (Or.inl ⟨env, f, ks, t, rfl, a, b, c, d⟩)
    | rule12 env es ks a b c => exact Or.inr (Or.inr (Or.inl ⟨env, es, ks, rfl, a, b, c⟩))
    | rule13 env es fn ks vs a b c d e => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨env, es, fn, ks, vs, rfl, a, b, c, d, e⟩)))
    | rule14 e env es ks a b c d => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, env, es, ks, rfl, a, b, c, d⟩))))
    | rule15 env ks x a b c => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨env, ks, x, rfl, a, b, c⟩)))))
    | rule16 bs e env ks x xvs a b c d f g i j =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨bs, e, env, ks, x, xvs, rfl, a, b, c, d, f, g, i, j⟩)))))
  · rintro (rfl | ⟨env, f, ks, t, rfl, a, b, c, d⟩ | ⟨env, es, ks, rfl, a, b, c⟩ | ⟨env, es, fn, ks, vs, rfl, a, b, c, d, e⟩ |
      ⟨e, env, es, ks, rfl, a, b, c, d⟩ | ⟨env, ks, x, rfl, a, b, c⟩ | ⟨bs, e, env, ks, x, xvs, rfl, a, b, c, d, f, g, i, j⟩)
    · exact .rule10 _
    · exact .rule11 _ _ _ _ _ a b c d
    · exact .rule12 _ _ _ _ a b c
    · exact .rule13 _ _ _ _ _ _ a b c d e
    · exact .rule14 _ _ _ _ _ a b c d
    · exact .rule15 _ _ _ _ a b c
    · exact .rule16 _ _ _ _ _ _ _ a b c d f g i j

/- HOL4: ∀l x. set l x ⇔ MEM x l -/
theorem SET_MEM {α : Type} [Nonempty α] (l : List α) (x : α) : LIST_TO_SET l x = MEM x l := by
  hol4 ⟨l x⟩ (Induct
  \\ simp_ [])

/- HOL4: ∀l. EVERY (set l) l -/
theorem EVERY_SET {α : Type} [Nonempty α] (l : List α) : EVERY (LIST_TO_SET l) l := by
  hol4 ⟨l⟩ (simp_ [EVERY_MEM, SET_MEM])

/- HOL4: valid_val_cont_ind for a fixed store (helper) -/
theorem valid_val_cont_ind (store : List store_entry) (P : val → Prop) (Q : List (fmap mlstring Nat × cont) → Prop) :
    (∀ n, P (val.SNum n)) ∧ (∀ b, P (val.SBool b)) ∧ (∀ p, P (val.Prim p)) ∧ (∀ w, P (val.Wrong w)) ∧
      (∀ e env xs, static_scope (UNION (FDOM env) (LIST_TO_SET xs)) e ∧ can_lookup env store → P (val.Proc env xs none e)) ∧
      (∀ e env x xs, static_scope (UNION (FDOM env) (LIST_TO_SET (x :: xs))) e ∧ can_lookup env store →
        P (val.Proc env xs (some x) e)) ∧
      (∀ ks, Q ks → P (val.Throw ks)) ∧
      (∀ l v1 v2, l < LENGTH store ∧ EL l store = store_entry.Pair (v1, v2) → P (val.PairP l)) ∧ P val.Null ∧ Q [] ∧
      (∀ env f ks t, static_scope (FDOM env) t ∧ static_scope (FDOM env) f ∧ Q ks ∧ can_lookup env store →
        Q ((env, cont.CondK t f) :: ks)) ∧
      (∀ env es ks, EVERY (static_scope (FDOM env)) es ∧ Q ks ∧ can_lookup env store → Q ((env, cont.ApplyK none es) :: ks)) ∧
      (∀ env es fn ks vs, P fn ∧ EVERY P vs ∧ EVERY (static_scope (FDOM env)) es ∧ Q ks ∧ can_lookup env store →
        Q ((env, cont.ApplyK (some (fn, vs)) es) :: ks)) ∧
      (∀ e env es ks, EVERY (static_scope (FDOM env)) es ∧ static_scope (FDOM env) e ∧ Q ks ∧ can_lookup env store →
        Q ((env, cont.BeginK es e) :: ks)) ∧
      (∀ env ks x, FDOM env x ∧ Q ks ∧ can_lookup env store → Q ((env, cont.SetK x) :: ks)) ∧
      (∀ bs e env ks x xvs, EVERY (FDOM env) (MAP Prod.fst xvs) ∧ EVERY P (MAP Prod.snd xvs) ∧ FDOM env x ∧
        EVERY (FDOM env) (MAP Prod.fst bs) ∧ EVERY (static_scope (FDOM env)) (MAP Prod.snd bs) ∧
        static_scope (FDOM env) e ∧ Q ks ∧ can_lookup env store → Q ((env, cont.LetinitK xvs x bs e) :: ks)) →
    (∀ v, valid_val store v → P v) ∧ ∀ ks, valid_cont store ks → Q ks := by
  intro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
  have E : ∀ l : List val, (∀ x, x ∈ l → P x) → EVERY P l := fun l h => by rw [Hol4Facts.EVERY_MEM]; exact h
  constructor
  · intro v h
    refine valid_val.rec (motive_1 := fun v _ => P v) (motive_2 := fun ks _ => Q ks)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · intro e env xs h; exact h5 e env xs h
    · intro e env x xs h; exact h6 e env x xs h
    · intro ks _ ih; exact h7 ks ih
    · intro l v1 v2 h; exact h8 l v1 v2 h
    · exact h9
    · exact h10
    · intro env f ks t a b _ d ih; exact h11 env f ks t ⟨a, b, ih, d⟩
    · intro env es ks a _ c ih; exact h12 env es ks ⟨a, ih, c⟩
    · intro env es fn ks vs _ _ c _ e ih1 ih2 ih3; exact h13 env es fn ks vs ⟨ih1, E _ ih2, c, ih3, e⟩
    · intro e env es ks a b _ d ih; exact h14 e env es ks ⟨a, b, ih, d⟩
    · intro env ks x a _ c ih; exact h15 env ks x ⟨a, ih, c⟩
    · intro bs e env ks x xvs a _ c d f g _ j ih1 ih2; exact h16 bs e env ks x xvs ⟨a, E _ ih1, c, d, f, g, ih2, j⟩
  · intro ks h
    refine valid_cont.rec (motive_1 := fun v _ => P v) (motive_2 := fun ks _ => Q ks)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · intro e env xs h; exact h5 e env xs h
    · intro e env x xs h; exact h6 e env x xs h
    · intro ks _ ih; exact h7 ks ih
    · intro l v1 v2 h; exact h8 l v1 v2 h
    · exact h9
    · exact h10
    · intro env f ks t a b _ d ih; exact h11 env f ks t ⟨a, b, ih, d⟩
    · intro env es ks a _ c ih; exact h12 env es ks ⟨a, ih, c⟩
    · intro env es fn ks vs _ _ c _ e ih1 ih2 ih3; exact h13 env es fn ks vs ⟨ih1, E _ ih2, c, ih3, e⟩
    · intro e env es ks a b _ d ih; exact h14 e env es ks ⟨a, b, ih, d⟩
    · intro env ks x a _ c ih; exact h15 env ks x ⟨a, ih, c⟩
    · intro bs e env ks x xvs a _ c d f g _ j ih1 ih2; exact h16 bs e env ks x xvs ⟨a, E _ ih1, c, d, f, g, ih2, j⟩

/- HOL4: ∀store l v1 v2.
    store❲l❳ = Mut v1 ⇒
    (∀v. valid_val store v ⇒ valid_val store❲l ↦ Mut v2❳ v) ∧ ∀ks. valid_cont store ks ⇒ valid_cont store❲l ↦ Mut v2❳ ks -/
theorem valid_LUPDATE_same (store : List store_entry) (l : Nat) (v1 : Option val) (v2 : Option val) :
    EL l store = store_entry.Mut v1 →
      (∀ (v : val), valid_val store v → valid_val (LUPDATE (store_entry.Mut v2) l store) v) ∧
        ∀ (ks : List (fmap mlstring Nat × cont)),
          valid_cont store ks → valid_cont (LUPDATE (store_entry.Mut v2) l store) ks := by
  hol4 ⟨store l v1 v2⟩ (rpt gen_tac
  \\ strip_tac
  \\ match_mp_tac valid_val_cont_ind
  \\ rpt strip_tac
  \\ simp_ [Once valid_val_cases]
  \\ simp_ [Once valid_cont_cases]
  \\ gvs [can_lookup_LUPDATE_same]
  \\ simp_ [EL_LUPDATE]
  \\ CASE_TAC
  \\ gvs [])

/- HOL4: ∀store l v1 v2 v. store❲l❳ = Mut v1 ⇒ valid_val store v ⇒ valid_val store❲l ↦ Mut v2❳ v -/
theorem valid_val_LUPDATE_same (store : List store_entry) (l : Nat) (v1 : Option val) (v2 : Option val) (v : val) :
    EL l store = store_entry.Mut v1 → valid_val store v → valid_val (LUPDATE (store_entry.Mut v2) l store) v := by
  hol4 ⟨store l v1 v2 v⟩ (rpt strip_tac
  \\ with_thm valid_LUPDATE_same (qspecl_then [store, l, v1, v2] drule_all)
  \\ simp_ [])

/- HOL4: ∀store l v1 v2 ks. store❲l❳ = Mut v1 ⇒ valid_cont store ks ⇒ valid_cont store❲l ↦ Mut v2❳ ks -/
theorem valid_cont_LUPDATE_same (store : List store_entry) (l : Nat) (v1 : Option val) (v2 : Option val) (ks : List (fmap mlstring Nat × cont)) :
    EL l store = store_entry.Mut v1 → valid_cont store ks → valid_cont (LUPDATE (store_entry.Mut v2) l store) ks := by
  hol4 ⟨store l v1 v2 ks⟩ (rpt strip_tac
  \\ with_thm valid_LUPDATE_same (qspecl_then [store, l, v1, v2] drule_all)
  \\ simp_ [])

/- HOL4: ∀store svs.
    (∀v. valid_val store v ⇒ valid_val (store ++ svs) v) ∧ ∀ks. valid_cont store ks ⇒ valid_cont (store ++ svs) ks -/
theorem valid_alloc (store : List store_entry) (svs : List store_entry) :
    (∀ (v : val), valid_val store v → valid_val (APPEND store svs) v) ∧
      ∀ (ks : List (fmap mlstring Nat × cont)), valid_cont store ks → valid_cont (APPEND store svs) ks := by
  hol4 ⟨store svs⟩ (rpt gen_tac
  \\ match_mp_tac valid_val_cont_ind
  \\ rpt strip_tac
  \\ simp_ [Once valid_val_cases]
  \\ simp_ [Once valid_cont_cases]
  \\ gvs [can_lookup_cases, EL_APPEND_lt]
  \\ irule FEVERY_MONO
  \\ pop_assum irule_at
  \\ Cases
  \\ rpt strip_tac
  \\ gvs [EL_APPEND_lt])

/- HOL4: ∀store svs v. valid_val store v ⇒ valid_val (store ++ svs) v -/
theorem valid_val_alloc (store : List store_entry) (svs : List store_entry) (v : val) :
    valid_val store v → valid_val (APPEND store svs) v := by
  hol4 ⟨store svs v⟩ (rpt strip_tac
  \\ with_thm valid_alloc (qspecl_then [store, svs] strip_assume_tac)
  \\ first_x_assum irule
  \\ simp_ [])

/- HOL4: ∀store svs ks. valid_cont store ks ⇒ valid_cont (store ++ svs) ks -/
theorem valid_cont_alloc (store : List store_entry) (svs : List store_entry) (ks : List (fmap mlstring Nat × cont)) :
    valid_cont store ks → valid_cont (APPEND store svs) ks := by
  hol4 ⟨store svs ks⟩ (rpt strip_tac
  \\ with_thm valid_alloc (qspecl_then [store, svs] strip_assume_tac)
  \\ first_x_assum irule
  \\ simp_ [])

/- HOL4: ∀xs store.
    allocate_list store xs =
    FOLDR (λx (store,tail). (let (l,store') = fresh_loc store (Pair (x,tail)) in (store',PairP l))) (store,Null) xs -/
theorem allocate_list_FOLDR (xs : List val) (store : List store_entry) :
    allocate_list store xs =
      FOLDR
        (fun x (store, tail) =>
          let (l, store') := fresh_loc store (store_entry.Pair (x, tail));
          (store', val.PairP l))
        (store, val.Null) xs := by
  hol4 ⟨xs store⟩ (Induct
  \\ simp_ [allocate_list_def, FOLDR])

/- HOL4: ∀xs store store' tail.
    EVERY (valid_val store) xs ∧ allocate_list store xs = (store',tail) ⇒
    ∃pairs. store' = store ++ pairs ∧ EVERY (valid_store_entry store') pairs ∧ valid_val store' tail -/
theorem allocate_list_valid (xs : List val) (store : List store_entry) (store' : List store_entry) (tail : val) :
    EVERY (valid_val store) xs ∧ allocate_list store xs = (store', tail) →
      ∃ pairs, store' = APPEND store pairs ∧ EVERY (valid_store_entry store') pairs ∧ valid_val store' tail := by
  hol4 ⟨xs store store' tail⟩ (Induct
  \\ simp_ [allocate_list_def]
  >- simp_ [Once valid_val_cases]
  \\ rpt strip_tac
  \\ gvs [fresh_loc_def, SNOC_APPEND]
  \\ rpt (pairarg_tac
          \\ gvs [])
  \\ first_x_assum drule
  \\ strip_tac
  \\ gvs []
  \\ qexists_tac (pairs ++ [store_entry.Pair (h, tail')])
  \\ simp_ [Once valid_val_cases, EL_APPEND2, EVERY_APPEND]
  \\ simp_ [Once valid_store_entry_cases, valid_val_alloc]
  \\ irule EVERY_MONOTONIC
  \\ first_x_assum irule_at
  \\ rpt strip_tac
  \\ gvs [valid_store_entry_cases, valid_val_alloc])

/- HOL4: listTheory.GENLIST_CONS (helper) -/
theorem GENLIST_CONS {α : Type} (f : Nat → α) (n : Nat) : GENLIST f (n + 1) = f 0 :: GENLIST (fun i => f (i + 1)) n := by
  induction n with
  | zero => simp [GENLIST, SNOC]
  | succ n ih => rw [GENLIST, ih]; simp [GENLIST, SNOC]

/- HOL4: ZIP with GENLIST SUC (helper) -/
theorem ZIP_GENLIST_SUC {α : Type} (xs : List α) (f : Nat → Nat) (n : Nat) :
    ZIP (xs, GENLIST (fun i => f i + 1) n) = (ZIP (xs, GENLIST f n)).map (fun p => (p.1, p.2 + 1)) := by
  induction n generalizing xs f with
  | zero => cases xs <;> simp [GENLIST, ZIP]
  | succ n ih =>
    rw [GENLIST_CONS, GENLIST_CONS]
    cases xs with
    | nil => simp [ZIP]
    | cons a xs => simp [Hol4Facts.ZIP_cons, ih xs (fun i => f (i + 1))]

/- HOL4: ∀xs store env.
    letrec_preinit store env xs = (store ++ GENLIST (K (Mut NONE)) (LENGTH xs),letrec_preinit_env env xs (LENGTH store)) -/
theorem letrec_preinit_APPEND {α : Type} [Nonempty α] (xs : List α) (store : List store_entry) (env : fmap α Nat) :
    letrec_preinit store env xs =
      (APPEND store (GENLIST (K (store_entry.Mut none)) (LENGTH xs)), letrec_preinit_env env xs (LENGTH store)) := by
  hol4 ⟨xs store env⟩ (simp_ [letrec_preinit_env_def]
  \\ Induct
  \\ simp_ [letrec_preinit_env_def, letrec_preinit_def, FUPDATE_LIST, fresh_loc_def, GENLIST_CONS]
  \\ rpt strip_tac
  \\ simp_ [ZIP_GENLIST_SUC, MAP_MAP_o, o_DEF, SNOC_APPEND]
  \\ hol_have ((K (store_entry.Mut none) : Nat → store_entry) = fun _ => store_entry.Mut none) by_ rfl
  \\ hol_have ((I : Nat → Nat) = fun i => i) by_ rfl
  \\ hol_have ((fun x : α × Nat => (x.1, store.length + (x.2 + 1))) = fun p => (p.1, store.length + 1 + p.2)) by_ (simp_ [Nat.add_comm, Nat.add_left_comm])
  \\ gvs [])

/- HOL4: listTheory.IMP_EVERY_LUPDATE (helper) -/
theorem IMP_EVERY_LUPDATE {α : Type} (P : α → Prop) (x : α) (l : List α) (i : Nat) :
    P x ∧ EVERY P l → EVERY P (LUPDATE x i l) := by
  induction l generalizing i with
  | nil => cases i <;> simp [LUPDATE, EVERY]
  | cons a l ih => cases i <;> simp_all [LUPDATE, EVERY]

/- HOL4: ∀store env xvs ks.
    EVERY (valid_store_entry store) store ∧ EVERY (FDOM env) (MAP FST xvs) ∧ EVERY (valid_val store) (MAP SND xvs) ∧
    valid_cont store ks ∧ can_lookup env store ⇒
    valid_cont (letinit store env xvs) ks ∧ can_lookup env (letinit store env xvs) ∧
    EVERY (valid_store_entry (letinit store env xvs)) (letinit store env xvs) -/
theorem letinit_valid (store : List store_entry) (env : fmap mlstring Nat) (xvs : List (mlstring × val)) (ks : List (fmap mlstring Nat × cont)) :
    EVERY (valid_store_entry store) store ∧
        EVERY (FDOM env) (MAP Prod.fst xvs) ∧
          EVERY (valid_val store) (MAP Prod.snd xvs) ∧ valid_cont store ks ∧ can_lookup env store →
      valid_cont (letinit store env xvs) ks ∧
        can_lookup env (letinit store env xvs) ∧ EVERY (valid_store_entry (letinit store env xvs)) (letinit store env xvs) := by
  hol4 ⟨store env xvs ks⟩ (Induct_on xvs
  \\ simp_ [letinit_def]
  >- (rpt strip_tac)
  \\ rpt gen_tac
  \\ strip_tac
  \\ first_x_assum irule
  \\ simp_ []
  \\ hol_have (FAPPLY env a < LENGTH store ∧ ∃ w, EL (FAPPLY env a) store = store_entry.Mut w) by_ ( fs [can_lookup_cases, FEVERY])
  \\ gvs []
  \\ simp_ [can_lookup_LUPDATE_same, valid_cont_LUPDATE_same]
  >- (irule IMP_EVERY_LUPDATE
      \\ simp_ [Once valid_store_entry_cases, valid_val_LUPDATE_same]
      \\ irule EVERY_MONOTONIC
      \\ qpat_x_assum (EVERY (valid_store_entry _) _) irule_at
      \\ rpt strip_tac
      \\ gvs [Once valid_store_entry_cases]
      \\ simp_ [Once valid_store_entry_cases, valid_val_LUPDATE_same])
  \\ irule EVERY_MONOTONIC
  \\ first_x_assum irule_at
  \\ rpt strip_tac
  \\ simp_ [valid_val_LUPDATE_same])

/- HOL4: ∀vs n. (∃m. sadd vs n = Val (SNum m)) ∨ ∃s. sadd vs n = Exception s -/
theorem sadd_num_or_exception (vs : List val) (n : Int) :
    (∃ m, sadd vs n = e_or_v.Val (val.SNum m)) ∨ ∃ s, sadd vs n = e_or_v.Exception s := by
  hol4 ⟨vs n⟩ (Induct
  \\ simp_ [sadd_def]
  \\ Cases
  \\ simp_ [sadd_def])

/- HOL4: ∀v vs n. (∀i. v ≠ SNum i) ⇒ sadd (v::vs) n = Exception «Arith-op applied to non-number» -/
theorem sadd_not_num_exception (v : val) (vs : List val) (n : Int) :
    (∀ (i : Int), ¬v = val.SNum i) → sadd (v :: vs) n = e_or_v.Exception (implode (lit "Arith-op applied to non-number")) := by
  hol4 ⟨v vs n⟩ (Cases
  \\ simp_ [sadd_def])

/- HOL4: ∀vs n. (∃m. smul vs n = Val (SNum m)) ∨ ∃s. smul vs n = Exception s -/
theorem smul_num_or_exception (vs : List val) (n : Int) :
    (∃ m, smul vs n = e_or_v.Val (val.SNum m)) ∨ ∃ s, smul vs n = e_or_v.Exception s := by
  hol4 ⟨vs n⟩ (Induct
  \\ simp_ [smul_def]
  \\ Cases
  \\ simp_ [smul_def])

/- HOL4: ∀v vs n. (∀i. v ≠ SNum i) ⇒ smul (v::vs) n = Exception «Arith-op applied to non-number» -/
theorem smul_not_num_exception (v : val) (vs : List val) (n : Int) :
    (∀ (i : Int), ¬v = val.SNum i) → smul (v :: vs) n = e_or_v.Exception (implode (lit "Arith-op applied to non-number")) := by
  hol4 ⟨v vs n⟩ (Cases
  \\ simp_ [smul_def])

/- HOL4: ∀vs. (∃m. sminus vs = Val (SNum m)) ∨ ∃s. sminus vs = Exception s -/
theorem sminus_num_or_exception (vs : List val) :
    (∃ m, sminus vs = e_or_v.Val (val.SNum m)) ∨ ∃ s, sminus vs = e_or_v.Exception s := by
  hol4 ⟨vs⟩ (Cases
  \\ simp_ [sminus_def]
  \\ Cases_on h
  \\ simp_ [sminus_def]
  \\ with_thm sadd_num_or_exception (qspecl_then [t, 0] assume_tac)
  \\ every_case_tac
  \\ gvs [])

/- HOL4: ∀v vs. (∀i. v ≠ SNum i) ⇒ sminus (v::vs) = Exception «Arith-op applied to non-number» -/
theorem sminus_not_num_exception (v : val) (vs : List val) :
    (∀ (i : Int), ¬v = val.SNum i) → sminus (v :: vs) = e_or_v.Exception (implode (lit "Arith-op applied to non-number")) := by
  hol4 ⟨v vs⟩ (Cases
  \\ simp_ [sminus_def])

/- HOL4: ∀vs. (∃b. seqv vs = Val (SBool b)) ∨ ∃s. seqv vs = Exception s -/
theorem seqv_bool_or_exception (vs : List val) :
    (∃ b, seqv vs = e_or_v.Val (val.SBool b)) ∨ ∃ s, seqv vs = e_or_v.Exception s := by
  hol4 ⟨vs⟩ (Cases
  \\ simp_ [seqv_def]
  \\ Cases_on t
  \\ simp_ [seqv_def]
  \\ Cases_on t'
  \\ simp_ [seqv_def])

/- HOL4: ∀v i. (∀i. v ≠ SNum i) ⇒ seqv [SNum i; v] = Val (SBool F) -/
theorem seqv_not_num_false (v : val) (i : Int) :
    (∀ (i : Int), ¬v = val.SNum i) → seqv [val.SNum i, v] = e_or_v.Val (val.SBool False) := by
  hol4 ⟨v i⟩ (Cases
  \\ simp_ [seqv_def])

/- HOL4: ∀v b. (∀b. v ≠ SBool b) ⇒ seqv [SBool b; v] = Val (SBool F) -/
theorem seqv_not_bool_false (v : val) (b : Prop) :
    (∀ (b : Prop), ¬v = val.SBool b) → seqv [val.SBool b, v] = e_or_v.Val (val.SBool False) := by
  hol4 ⟨v b⟩ (Cases
  \\ simp_ [seqv_def]
  \\ rpt strip_tac
  \\ first_x_assum (qspecl_then [f] mp_tac)
  \\ simp_ [])

/- HOL4: ∀v v'. (∀i. v ≠ SNum i) ∧ (∀b. v ≠ SBool b) ⇒ seqv [v; v'] = Val (SBool F) -/
theorem seqv_not_num_or_bool_false (v : val) (v' : val) :
    ((∀ (i : Int), ¬v = val.SNum i) ∧ ∀ (b : Prop), ¬v = val.SBool b) → seqv [v, v'] = e_or_v.Val (val.SBool False) := by
  hol4 ⟨v v'⟩ (Cases
  \\ simp_ [seqv_def]
  \\ rpt strip_tac
  \\ gvs [])

/- HOL4: ∀v store ks.
    (∀l. v ≠ PairP l) ⇒
    (case v of
       Prim v10 => (store,ks,Exception «Can't take car of non-pair»)
     | SNum v11 => (store,ks,Exception «Can't take car of non-pair»)
     | Wrong v12 => (store,ks,Exception «Can't take car of non-pair»)
     | SBool v13 => (store,ks,Exception «Can't take car of non-pair»)
     | Proc v14 v15 v16 v17 => (store,ks,Exception «Can't take car of non-pair»)
     | Throw v18 => (store,ks,Exception «Can't take car of non-pair»)
     | PairP l => (store,ks,Val (FST (pair_entry store❲l❳)))
     | Null => (store,ks,Exception «Can't take car of non-pair»)) = (store,ks,Exception «Can't take car of non-pair») -/
theorem car_not_pairp_exception {α : Type} [Nonempty α] (v : val) (store : List store_entry) (ks : α) :
    (∀ (l : Nat), ¬v = val.PairP l) →
      (match v with
        | .PairP l => (store, ks, e_or_v.Val (Prod.fst (pair_entry (EL l store))))
        | _ => (store, ks, e_or_v.Exception (implode (lit "Can't take car of non-pair")))) =
        (store, ks, e_or_v.Exception (implode (lit "Can't take car of non-pair"))) := by
  hol4 ⟨v store ks⟩ (Cases
  \\ simp_ [])

/- HOL4: ∀v store ks.
    (∀l. v ≠ PairP l) ⇒
    (case v of
       Prim v10 => (store,ks,Exception «Can't take cdr of non-pair»)
     | SNum v11 => (store,ks,Exception «Can't take cdr of non-pair»)
     | Wrong v12 => (store,ks,Exception «Can't take cdr of non-pair»)
     | SBool v13 => (store,ks,Exception «Can't take cdr of non-pair»)
     | Proc v14 v15 v16 v17 => (store,ks,Exception «Can't take cdr of non-pair»)
     | Throw v18 => (store,ks,Exception «Can't take cdr of non-pair»)
     | PairP l => (store,ks,Val (SND (pair_entry store❲l❳)))
     | Null => (store,ks,Exception «Can't take cdr of non-pair»)) = (store,ks,Exception «Can't take cdr of non-pair») -/
theorem cdr_not_pairp_exception {α : Type} [Nonempty α] (v : val) (store : List store_entry) (ks : α) :
    (∀ (l : Nat), ¬v = val.PairP l) →
      (match v with
        | .PairP l => (store, ks, e_or_v.Val (Prod.snd (pair_entry (EL l store))))
        | _ => (store, ks, e_or_v.Exception (implode (lit "Can't take cdr of non-pair")))) =
        (store, ks, e_or_v.Exception (implode (lit "Can't take cdr of non-pair"))) := by
  hol4 ⟨v store ks⟩ (Cases
  \\ simp_ [])

/- HOL4: ∀v store ks.
    v ≠ Null ⇒
    (case v of
       Prim v10 => (store,ks,Val (SBool F))
     | SNum v11 => (store,ks,Val (SBool F))
     | Wrong v12 => (store,ks,Val (SBool F))
     | SBool v13 => (store,ks,Val (SBool F))
     | Proc v14 v15 v16 v17 => (store,ks,Val (SBool F))
     | Throw v18 => (store,ks,Val (SBool F))
     | PairP v19 => (store,ks,Val (SBool F))
     | Null => (store,ks,Val (SBool T))) = (store,ks,Val (SBool F)) -/
theorem isnull_not_null_false {α β : Type} [Nonempty α] [Nonempty β] (v : val) (store : α) (ks : β) :
    ¬v = val.Null →
      (match v with
        | .Null => (store, ks, e_or_v.Val (val.SBool True))
        | _ => (store, ks, e_or_v.Val (val.SBool False))) =
        (store, ks, e_or_v.Val (val.SBool False)) := by
  hol4 ⟨v store ks⟩ (Cases
  \\ simp_ [])

/- HOL4: ∀v store ks.
    (∀l. v ≠ PairP l) ⇒
    (case v of
       Prim v10 => (store,ks,Val (SBool F))
     | SNum v11 => (store,ks,Val (SBool F))
     | Wrong v12 => (store,ks,Val (SBool F))
     | SBool v13 => (store,ks,Val (SBool F))
     | Proc v14 v15 v16 v17 => (store,ks,Val (SBool F))
     | Throw v18 => (store,ks,Val (SBool F))
     | PairP l => (store,ks,Val (SBool T))
     | Null => (store,ks,Val (SBool F))) = (store,ks,Val (SBool F)) -/
theorem ispair_not_pairp_false {α β : Type} [Nonempty α] [Nonempty β] (v : val) (store : α) (ks : β) :
    (∀ (l : Nat), ¬v = val.PairP l) →
      (match v with
        | .PairP _ => (store, ks, e_or_v.Val (val.SBool True))
        | _ => (store, ks, e_or_v.Val (val.SBool False))) =
        (store, ks, e_or_v.Val (val.SBool False)) := by
  hol4 ⟨v store ks⟩ (Cases
  \\ simp_ [])

/- HOL4: listTheory.EVERY_EL, one direction (helper) -/
theorem EVERY_EL_IMP {α : Type} [Nonempty α] (P : α → Prop) (l : List α) (n : Nat) :
    EVERY P l → n < l.length → P (EL n l) := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih => cases n <;> simp_all [EVERY, EL, HD, TL]

/- HOL4: helper (valid_store_entry after allocation) -/
theorem valid_store_entry_alloc (store svs : List store_entry) (x : store_entry) :
    valid_store_entry store x → valid_store_entry (APPEND store svs) x := by
  hol4 ⟨store svs x⟩ (rpt strip_tac
  \\ gvs [valid_store_entry_cases, valid_val_alloc])

/- HOL4: helper (inline in valid_application_progress and valid_state_progress) -/
theorem valid_store_alloc (store : List store_entry) (svs : List store_entry) :
    EVERY (valid_store_entry store) store ∧ EVERY (valid_store_entry (APPEND store svs)) svs →
      EVERY (valid_store_entry (APPEND store svs)) (APPEND store svs) := by
  hol4 ⟨store svs⟩ (rpt strip_tac
  \\ simp_ [EVERY_APPEND]
  \\ irule EVERY_MONOTONIC
  \\ qpat_x_assum (EVERY (valid_store_entry _) store) irule_at
  \\ rpt strip_tac
  \\ gvs [valid_store_entry_cases, valid_val_alloc])

/- HOL4: helper (inline in valid_application_progress and valid_state_progress) -/
theorem can_lookup_alloc {α : Type} [Nonempty α] (env : fmap α Nat) (store : List store_entry) (p : α) (w : Option val) :
    can_lookup env store → can_lookup (FUPDATE env (p, LENGTH store)) (APPEND store [store_entry.Mut w]) := by
  hol4 ⟨env store p w⟩ (rpt strip_tac
  \\ gvs [can_lookup_cases]
  \\ irule FEVERY_STRENGTHEN_THM
  \\ simp_ [EL_APPEND2]
  \\ irule FEVERY_MONO
  \\ pop_assum irule_at
  \\ Cases
  \\ rpt strip_tac
  \\ gvs [EL_APPEND_lt])

/- HOL4: helper, inversion of valid_val for closures -/
theorem valid_val_Proc_none (store : List store_entry) (env : fmap mlstring Nat) (xs : List mlstring) (e : exp) :
    valid_val store (val.Proc env xs none e) = (static_scope (UNION (FDOM env) (LIST_TO_SET xs)) e ∧ can_lookup env store) := by
  exact propext ⟨fun h => by cases h; assumption, fun h => .rule5 _ _ _ _ h⟩

/- HOL4: helper, inversion of valid_val for closures -/
theorem valid_val_Proc_some (store : List store_entry) (env : fmap mlstring Nat) (x : mlstring) (xs : List mlstring) (e : exp) :
    valid_val store (val.Proc env xs (some x) e) =
      (static_scope (UNION (FDOM env) (LIST_TO_SET (x :: xs))) e ∧ can_lookup env store) := by
  exact propext ⟨fun h => by cases h; assumption, fun h => .rule6 _ _ _ _ _ h⟩

/- HOL4: helper (pred_set reasoning on FDOM of an update) -/
theorem FDOM_FUPDATE_UNION {α β : Type} (f : fmap α β) (k : α) (v : β) (s : HOL.set α) :
    UNION (FDOM (FUPDATE f (k, v))) s = UNION (FDOM f) (INSERT k s) := by
  funext y
  apply propext
  have e : FDOM (FUPDATE f (k, v)) y = (y = k ∨ FDOM f y) := Hol4Facts.FDOM_FUPDATE f k y v
  show (FDOM (FUPDATE f (k, v)) y ∨ s y) ↔ (FDOM f y ∨ (y = k ∨ s y))
  rw [e]
  constructor
  · rintro ((h | h) | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h

/- HOL4: helper (FDOM of an update as a union with a set of one element) -/
theorem FDOM_FUPDATE_set {α β : Type} [Nonempty α] (f : fmap α β) (k : α) (v : β) :
    FDOM (FUPDATE f (k, v)) = UNION (FDOM f) (LIST_TO_SET [k]) := by
  funext y
  apply propext
  have e : FDOM (FUPDATE f (k, v)) y = (y = k ∨ FDOM f y) := Hol4Facts.FDOM_FUPDATE f k y v
  rw [e]
  show _ ↔ (FDOM f y ∨ LIST_TO_SET [k] y)
  have m : LIST_TO_SET [k] y = (y = k) := by simp [LIST_TO_SET]
  rw [m]
  exact Or.comm

/- HOL4: helper (can_lookup after allocation) -/
theorem can_lookup_append {α : Type} [Nonempty α] (env : fmap α Nat) (store svs : List store_entry) :
    can_lookup env store → can_lookup env (APPEND store svs) := by
  hol4 ⟨env store svs⟩ (rpt strip_tac
  \\ gvs [can_lookup_cases]
  \\ irule FEVERY_MONO
  \\ pop_assum irule_at
  \\ Cases
  \\ rpt strip_tac
  \\ gvs [EL_APPEND_lt])

/- HOL4: helper (pred_set reasoning) -/
theorem UNION_INSERT_move {α : Type} (a : α) (s t : HOL.set α) : UNION (INSERT a s) t = UNION s (INSERT a t) := by
  funext y
  exact propext ⟨fun h => h.elim (fun h => h.elim (fun e => Or.inr (Or.inl e)) Or.inl) (fun h => Or.inr (Or.inr h)),
    fun h => h.elim (fun h => Or.inl (Or.inr h)) (fun h => h.elim (fun e => Or.inl (Or.inl e)) Or.inr)⟩

/- HOL4: helper (pred_setTheory.INSERT_COMM) -/
theorem INSERT_swap {α : Type} (a b : α) (s : HOL.set α) : INSERT a (INSERT b s) = INSERT b (INSERT a s) := by
  funext y
  exact propext ⟨fun h => h.elim (fun e => Or.inr (Or.inl e)) (fun h => h.elim Or.inl (fun h => Or.inr (Or.inr h))),
    fun h => h.elim (fun e => Or.inr (Or.inl e)) (fun h => h.elim Or.inl (fun h => Or.inr (Or.inr h)))⟩

/- HOL4: helper (the Proc case of valid_application_progress) -/
theorem parameterize_valid (xs : List mlstring) (store : List store_entry) (ks : List (fmap mlstring Nat × cont))
    (env : fmap mlstring Nat) (xp : Option mlstring) (e : exp) (vs : List val) :
    valid_val store (val.Proc env xs xp e) ∧ EVERY (valid_val store) vs ∧ valid_cont store ks ∧
        EVERY (valid_store_entry store) store →
      ∃ store' e', scheme_semantics.parameterize store env xs xp e vs = (store', e') ∧ valid_state store' ks e' := by
  hol4 ⟨xs store ks env xp e vs⟩ (Induct_on xs
  >- (rpt strip_tac
      \\ Cases_on xp
      >- (Cases_on vs
          >- (gvs [parameterize_def]
              \\ simp_ [Once valid_state_cases]
              \\ gvs [valid_val_Proc_none]
              \\ gvs [LIST_TO_SET, UNION_EMPTY])
          \\ simp_ [parameterize_def]
          \\ simp_ [Once valid_state_cases])
      \\ gvs [parameterize_def, fresh_loc_def, valid_val_Proc_some]
      \\ rpt (pairarg_tac
              \\ gvs [])
      \\ drule_all allocate_list_valid
      \\ strip_tac
      \\ gvs [SNOC_APPEND]
      \\ simp_ [Once valid_state_cases, FDOM_FUPDATE_set, valid_cont_alloc]
      \\ hol_have (store.length + pairs.length = LENGTH (APPEND store pairs)) by_ simp_ []
      \\ conj_tac
      >- (with_thm can_lookup_alloc (qspecl_then [env, APPEND store pairs, x, some listv] mp_tac)
          \\ simp_ [can_lookup_append])
      \\ simp_ [Once valid_store_entry_cases, valid_val_alloc]
      \\ conj_tac
      >- (irule EVERY_MONOTONIC
          \\ qpat_x_assum (EVERY (valid_store_entry store) _) irule_at
          \\ rpt strip_tac
          \\ simp_ [valid_store_entry_alloc])
      \\ irule EVERY_MONOTONIC
      \\ qpat_x_assum (EVERY (valid_store_entry _) pairs) irule_at
      \\ rpt strip_tac
      \\ simp_ [valid_store_entry_alloc])
  \\ rpt strip_tac
  \\ Cases_on vs
  >- (simp_ [parameterize_def]
      \\ simp_ [Once valid_state_cases])
  \\ simp_ [parameterize_def, fresh_loc_def, SNOC_APPEND]
  \\ first_x_assum irule
  \\ gvs [valid_cont_alloc]
  >- (Cases_on xp
      >- (gvs [valid_val_Proc_none, can_lookup_alloc]
          \\ gvs [FDOM_FUPDATE_UNION, UNION_INSERT_move])
      \\ gvs [valid_val_Proc_some, can_lookup_alloc]
      \\ gvs [FDOM_FUPDATE_UNION, UNION_INSERT_move]
      \\ simp_ [Once INSERT_swap])
  >- (irule EVERY_MONOTONIC
      \\ qpat_x_assum (EVERY (valid_val _) _) irule_at
      \\ rpt strip_tac
      \\ simp_ [valid_val_alloc])
  \\ simp_ [Once valid_store_entry_cases, valid_val_alloc]
  \\ irule EVERY_MONOTONIC
  \\ qpat_x_assum (EVERY (valid_store_entry _) _) irule_at
  \\ rpt strip_tac
  \\ simp_ [valid_store_entry_alloc])

/- HOL4: ∀store ks fn vs.
    valid_val store fn ∧ EVERY (valid_val store) vs ∧ valid_cont store ks ∧ EVERY (valid_store_entry store) store ⇒
    ∃store' ks' state'. application store ks fn vs = (store',ks',state') ∧ valid_state store' ks' state' -/
theorem valid_application_progress (store : List store_entry) (ks : List (fmap mlstring Nat × cont)) (fn : val) (vs : List val) :
    valid_val store fn ∧ EVERY (valid_val store) vs ∧ valid_cont store ks ∧ EVERY (valid_store_entry store) store →
      ∃ store' ks' state', application store ks fn vs = (store', ks', state') ∧ valid_state store' ks' state' := by
  hol4 ⟨store ks fn vs⟩ (rpt strip_tac
  \\ Cases_on fn
  >~ [(val.Prim _)]
  >- (Cases_on p
      >~ [prim.SAdd]
      >- (with_thm sadd_num_or_exception (qspecl_then [vs, 0] strip_assume_tac)
          \\ simp_ [application_def]
          \\ gvs []
          \\ simp_ [Once valid_state_cases]
          \\ simp_ [Once valid_val_cases])
      >~ [prim.SMul]
      >- (with_thm smul_num_or_exception (qspecl_then [vs, 1] strip_assume_tac)
          \\ simp_ [application_def]
          \\ gvs []
          \\ simp_ [Once valid_state_cases]
          \\ simp_ [Once valid_val_cases])
      >~ [prim.SMinus]
      >- (with_thm sminus_num_or_exception (qspecl_then [vs] strip_assume_tac)
          \\ simp_ [application_def]
          \\ gvs []
          \\ simp_ [Once valid_state_cases]
          \\ simp_ [Once valid_val_cases])
      >~ [prim.SEqv]
      >- (with_thm seqv_bool_or_exception (qspecl_then [vs] strip_assume_tac)
          \\ simp_ [application_def]
          \\ gvs []
          \\ simp_ [Once valid_state_cases]
          \\ simp_ [Once valid_val_cases])
      >~ [prim.CallCC]
      >- (Cases_on vs
          >- (simp_ [application_def]
              \\ simp_ [Once valid_state_cases])
          \\ Cases_on t
          \\ simp_ [application_def]
          \\ simp_ [Once valid_state_cases]
          \\ simp_ [Once valid_val_cases]
          \\ simp_ [Once valid_cont_cases]
          \\ simp_ [can_lookup_cases, FEVERY_FEMPTY]
          \\ gvs [])
      >~ [prim.Cons]
      >- (Cases_on vs
          >- (simp_ [application_def]
              \\ simp_ [Once valid_state_cases])
          \\ Cases_on t
          >- (simp_ [application_def]
              \\ simp_ [Once valid_state_cases])
          \\ reverse (Cases_on t')
          >- (simp_ [application_def]
              \\ simp_ [Once valid_state_cases])
          \\ simp_ [application_def, fresh_loc_def]
          \\ simp_ [Once valid_state_cases]
          \\ gvs []
          \\ simp_ [Once valid_val_cases, SNOC_APPEND, EL_APPEND2, EVERY_APPEND, valid_cont_alloc]
          \\ simp_ [Once valid_store_entry_cases, valid_val_alloc]
          \\ irule EVERY_MONOTONIC
          \\ first_x_assum irule_at
          \\ rpt strip_tac
          \\ gvs [Once valid_store_entry_cases]
          \\ simp_ [Once valid_store_entry_cases, valid_val_alloc])
      >~ [prim.Car]
      >- (Cases_on vs
          >- (simp_ [application_def]
              \\ simp_ [Once valid_state_cases])
          \\ reverse (Cases_on t)
          >- (simp_ [application_def]
              \\ simp_ [Once valid_state_cases])
          \\ Cases_on h
          \\ simp_ [application_def]
          \\ simp_ [Once valid_state_cases]
          \\ fs [EVERY]
          \\ qpat_x_assum (valid_val _ (val.PairP _)) mp_tac
          \\ simp_ [Once valid_val_cases]
          \\ strip_tac
          \\ drule_all EVERY_EL_IMP
          \\ gvs [valid_store_entry_cases, pair_entry_def])
      >~ [prim.Cdr]
      >- (Cases_on vs
          >- (simp_ [application_def]
              \\ simp_ [Once valid_state_cases])
          \\ reverse (Cases_on t)
          >- (simp_ [application_def]
              \\ simp_ [Once valid_state_cases])
          \\ Cases_on h
          \\ simp_ [application_def]
          \\ simp_ [Once valid_state_cases]
          \\ fs [EVERY]
          \\ qpat_x_assum (valid_val _ (val.PairP _)) mp_tac
          \\ simp_ [Once valid_val_cases]
          \\ strip_tac
          \\ drule_all EVERY_EL_IMP
          \\ gvs [valid_store_entry_cases, pair_entry_def])
      >~ [prim.IsNull]
      >- (Cases_on vs
          >- (simp_ [application_def]
              \\ simp_ [Once valid_state_cases])
          \\ reverse (Cases_on t)
          >- (simp_ [application_def]
              \\ simp_ [Once valid_state_cases])
          \\ Cases_on h
          \\ simp_ [application_def]
          \\ simp_ [Once valid_state_cases]
          \\ simp_ [Once valid_val_cases]
          \\ gvs [])
      \\ Cases_on vs
      >- (simp_ [application_def]
          \\ simp_ [Once valid_state_cases])
      \\ reverse (Cases_on t)
      >- (simp_ [application_def]
          \\ simp_ [Once valid_state_cases])
      \\ Cases_on h
      \\ simp_ [application_def]
      \\ simp_ [Once valid_state_cases]
      \\ simp_ [Once valid_val_cases]
      \\ gvs [])
  >~ [(val.Proc _ _ _ _)]
  >- (with_thm parameterize_valid (qspecl_then [l, store, ks, f, o, e, vs] mp_tac)
      \\ simp_ []
      \\ strip_tac
      \\ simp_ [application_def])
  >~ [(val.Throw _)]
  >- (Cases_on vs
      >- (simp_ [application_def]
          \\ simp_ [Once valid_state_cases])
      \\ Cases_on t
      \\ simp_ [application_def]
      \\ simp_ [Once valid_state_cases]
      \\ gvs [Once valid_val_cases])
  \\ simp_ [application_def]
  \\ simp_ [Once valid_state_cases])

/- HOL4: helper (inversion of valid_state) -/
theorem valid_state_Exp (store : List store_entry) (ks : List (fmap mlstring Nat × cont)) (env : fmap mlstring Nat) (e : exp) :
    valid_state store ks (e_or_v.Exp env e) = (static_scope (FDOM env) e ∧ valid_cont store ks ∧ can_lookup env store ∧
      EVERY (valid_store_entry store) store) := by
  exact propext ⟨fun h => by cases h; assumption, fun h => .rule2 _ _ _ _ h⟩

/- HOL4: helper (inversion of valid_state) -/
theorem valid_state_Val (store : List store_entry) (ks : List (fmap mlstring Nat × cont)) (v : val) :
    valid_state store ks (e_or_v.Val v) = (valid_val store v ∧ valid_cont store ks ∧ EVERY (valid_store_entry store) store) := by
  exact propext ⟨fun h => by cases h; assumption, fun h => .rule1 _ _ _ h⟩

/- HOL4: helper (inversion of valid_state) -/
theorem valid_state_Exception (store : List store_entry) (ks : List (fmap mlstring Nat × cont)) (s : mlstring) :
    valid_state store ks (e_or_v.Exception s) = True := by
  exact propext ⟨fun _ => trivial, fun _ => .rule3 _ _ _⟩

/- HOL4: helper (the Letrec cases of valid_state_progress) -/
theorem letrec_preinit_valid (xs : List mlstring) (store : List store_entry) (env : fmap mlstring Nat)
    (ks : List (fmap mlstring Nat × cont)) :
    can_lookup env store ∧ valid_cont store ks ∧ EVERY (valid_store_entry store) store →
      ∃ store' env', letrec_preinit store env xs = (store', env') ∧ can_lookup env' store' ∧ valid_cont store' ks ∧
        EVERY (valid_store_entry store') store' ∧ FDOM env' = UNION (FDOM env) (LIST_TO_SET xs) := by
  hol4 ⟨xs store env ks⟩ (Induct_on xs
  >- (rpt strip_tac
      \\ simp_ [letrec_preinit_def]
      \\ simp_ [LIST_TO_SET, UNION_EMPTY])
  \\ rpt strip_tac
  \\ simp_ [letrec_preinit_def, fresh_loc_def, SNOC_APPEND]
  \\ first_x_assum (qspecl_then [store ++ [store_entry.Mut none], FUPDATE env (h, store.length), ks] mp_tac)
  \\ hol_have (can_lookup (FUPDATE env (h, store.length)) (store ++ [store_entry.Mut none])) by_
       (with_thm can_lookup_alloc (qspecl_then [env, store, h, none] mp_tac)
        \\ simp_ [])
  \\ hol_have (EVERY (valid_store_entry (store ++ [store_entry.Mut none])) (store ++ [store_entry.Mut none])) by_
       (irule valid_store_alloc
        \\ simp_ [valid_store_entry_cases])
  \\ simp_ [valid_cont_alloc]
  \\ strip_tac
  \\ simp_ [FDOM_FUPDATE_UNION, UNION_INSERT_move])

/- HOL4: helper (EVERY_SET in a union) -/
theorem EVERY_UNION_set (a : mlstring → Prop) (l : List mlstring) : EVERY (UNION a (LIST_TO_SET l)) l := by
  hol4 ⟨a l⟩ (rpt strip_tac
  \\ irule EVERY_MONOTONIC
  \\ qexists_tac (LIST_TO_SET l)
  \\ simp_ [EVERY_SET]
  \\ rpt strip_tac
  \\ simp_ [UNION, IN_DEF])

/- HOL4: listTheory.EVERY_REVERSE (helper) -/
theorem EVERY_REVERSE {α : Type} (P : α → Prop) (l : List α) : EVERY P l.reverse = EVERY P l := by
  simp only [Hol4Facts.EVERY_MEM, List.mem_reverse]

/- HOL4: helper (valid_store_entry after an update of a mutable entry) -/
theorem valid_store_entry_LUPDATE (store : List store_entry) (l : Nat) (v1 v2 : Option val) (x : store_entry) :
    EL l store = store_entry.Mut v1 ∧ valid_store_entry store x →
      valid_store_entry (LUPDATE (store_entry.Mut v2) l store) x := by
  hol4 ⟨store l v1 v2 x⟩ (rpt strip_tac
  \\ drule valid_LUPDATE_same
  \\ strip_tac
  \\ gvs [valid_store_entry_cases])

/- HOL4: helper (EVERY_SET in a union with an insertion) -/
theorem EVERY_UNION_INSERT (a : mlstring → Prop) (x : mlstring) (l : List mlstring) :
    EVERY (UNION a (INSERT x (LIST_TO_SET l))) l := by
  hol4 ⟨a x l⟩ (with_thm UNION_INSERT_move (qspecl_then [x, a, LIST_TO_SET l] (gsym mp_tac))
  \\ simp_ [EVERY_UNION_set])

/- HOL4: helper (the Letrecstar case of valid_state_progress) -/
theorem static_scope_MAP_Set (bs : List (mlstring × exp)) (env : mlstring → Prop) :
    EVERY env (MAP Prod.fst bs) ∧ EVERY (static_scope env) (MAP Prod.snd bs) →
      EVERY (static_scope env) (MAP (fun (x, y) => exp.Set x y) bs) := by
  hol4 ⟨bs env⟩ (Induct_on bs
  >- simp_ []
  \\ Cases
  \\ rpt strip_tac
  \\ gvs [static_scope_def])

/- HOL4: ∀state store ks.
    valid_state store ks state ⇒
    ∃store' ks' state'. $step (store,ks,state) = (store',ks',state') ∧ valid_state store' ks' state' -/
theorem valid_state_progress (state : e_or_v) (store : List store_entry) (ks : List (fmap mlstring Nat × cont)) :
    valid_state store ks state →
      ∃ store' ks' state', step (store, ks, state) = (store', ks', state') ∧ valid_state store' ks' state' := by
  hol4 ⟨state store ks⟩ (rpt strip_tac
  \\ Cases_on state
  >~ [(e_or_v.Exp _ _)]
  >- (gvs [valid_state_Exp, valid_state_Val]
      \\ Cases_on e
      >~ [(exp.Ident _)]
      >- (simp_ [step_def]
          \\ gvs [Once static_scope_def]
          \\ hol_have (FAPPLY f m < LENGTH store ∧ ∃ w, EL (FAPPLY f m) store = store_entry.Mut w) by_ ( fs [can_lookup_cases, FEVERY])
          \\ gvs []
          \\ drule_all EVERY_EL_IMP
          \\ strip_tac
          \\ Cases_on w
          \\ gvs [mut_entry_def, valid_store_entry_cases]
          \\ simp_ [valid_state_Val, valid_state_Exp, valid_state_Exception])
      >~ [(exp.Letrec _ _)]
      >- (Cases_on l
          >- (simp_ [step_def]
              \\ simp_ [valid_state_Val, valid_state_Exp, valid_state_Exception]
              \\ gvs [Once static_scope_def]
              \\ gvs [LIST_TO_SET, UNION_EMPTY])
          \\ PairCases_on h
          \\ simp_ [step_def]
          \\ with_thm letrec_preinit_valid (qspecl_then [MAP Prod.fst ((h0, h1) :: t), store, f, ks] mp_tac)
          \\ simp_ []
          \\ strip_tac
          \\ gvs [Once static_scope_def]
          \\ simp_ [valid_state_Val, valid_state_Exp, valid_state_Exception]
          \\ simp_ [Once valid_cont_cases]
          \\ irule EVERY_UNION_INSERT)
      >~ [(exp.Letrecstar _ _)]
      >- (simp_ [step_def]
          \\ with_thm letrec_preinit_valid (qspecl_then [MAP Prod.fst l, store, f, ks] mp_tac)
          \\ simp_ []
          \\ strip_tac
          \\ gvs [Once static_scope_def]
          \\ simp_ [valid_state_Val, valid_state_Exp, valid_state_Exception]
          \\ simp_ [Once static_scope_def]
          \\ irule static_scope_MAP_Set
          \\ simp_ [EVERY_UNION_set])
      >~ [(exp.Lambda _ _ _)]
      >- (simp_ [step_def]
          \\ simp_ [valid_state_Val]
          \\ simp_ [Once valid_val_cases]
          \\ Cases_on o
          \\ gvs [static_scope_def])
      \\ simp_ [step_def, lit_to_val_def]
      \\ rpt CASE_TAC
      \\ simp_ [valid_state_Val, valid_state_Exp, valid_state_Exception]
      \\ simp_ [Once valid_val_cases]
      \\ gvs [Once static_scope_def]
      \\ simp_ [Once valid_cont_cases])
  >~ [(e_or_v.Val _)]
  >- (Cases_on ks
      >- (simp_ [step_def, return_def]
          \\ simp_ [valid_state_Val, valid_state_Exp, valid_state_Exception]
          \\ gvs [valid_state_Exp, valid_state_Val])
      \\ PairCases_on h
      \\ Cases_on h1
      >~ [(cont.CondK _ _)]
      >- (simp_ [step_def, return_def]
          \\ CASE_TAC
          \\ gvs [valid_state_Exp, valid_state_Val]
          \\ qpat_x_assum (valid_cont _ (_ :: _)) mp_tac
          \\ simp_ [Once valid_cont_cases]
          \\ strip_tac
          \\ simp_ [valid_state_Val, valid_state_Exp, valid_state_Exception])
      >~ [(cont.BeginK _ _)]
      >- (simp_ [step_def, return_def]
          \\ CASE_TAC
          \\ gvs [valid_state_Exp, valid_state_Val]
          \\ qpat_x_assum (valid_cont _ (_ :: _)) mp_tac
          \\ simp_ [Once valid_cont_cases]
          \\ strip_tac
          \\ simp_ [valid_state_Val, valid_state_Exp, valid_state_Exception]
          \\ simp_ [Once valid_cont_cases])
      >~ [(cont.SetK _)]
      >- (simp_ [step_def, return_def]
          \\ gvs [valid_state_Exp, valid_state_Val]
          \\ qpat_x_assum (valid_cont _ (_ :: _)) mp_tac
          \\ simp_ [Once valid_cont_cases]
          \\ strip_tac
          \\ simp_ [valid_state_Val, valid_state_Exp, valid_state_Exception]
          \\ hol_have (FAPPLY h0 m < LENGTH store ∧ ∃ w, EL (FAPPLY h0 m) store = store_entry.Mut w) by_ ( fs [can_lookup_cases, FEVERY])
          \\ gvs []
          \\ simp_ [valid_cont_LUPDATE_same]
          \\ simp_ [Once valid_val_cases]
          \\ irule IMP_EVERY_LUPDATE
          \\ simp_ [Once valid_store_entry_cases, valid_val_LUPDATE_same]
          \\ irule EVERY_MONOTONIC
          \\ qpat_x_assum (EVERY (valid_store_entry _) _) irule_at
          \\ rpt strip_tac
          \\ irule valid_store_entry_LUPDATE
          \\ simp_ [])
      >~ [(cont.LetinitK _ _ _ _)]
      >- (simp_ [step_def, return_def]
          \\ CASE_TAC
          \\ gvs [valid_state_Exp, valid_state_Val]
          \\ qpat_x_assum (valid_cont _ (_ :: _)) mp_tac
          \\ simp_ [Once valid_cont_cases]
          \\ strip_tac
          >- (simp_ [valid_state_Val, valid_state_Exp, valid_state_Exception]
              \\ with_thm letinit_valid (qspecl_then [store, h0, (m, v) :: l, t] mp_tac)
              \\ simp_ []
              \\ gvs [EVERY_REVERSE])
          \\ CASE_TAC
          \\ simp_ [valid_state_Val, valid_state_Exp, valid_state_Exception]
          \\ simp_ [Once valid_cont_cases]
          \\ gvs []
          \\ gvs [EVERY_REVERSE])
      >~ [(cont.ApplyK _ _)]
      >- (simp_ [step_def]
          \\ Cases_on l
          >- (Cases_on o
              >- (simp_ [return_def]
                  \\ irule valid_application_progress
                  \\ gvs [valid_state_Exp, valid_state_Val]
                  \\ qpat_x_assum (valid_cont _ (_ :: _)) mp_tac
                  \\ simp_ [Once valid_cont_cases]
                  \\ strip_tac
                  \\ gvs [EVERY_REVERSE])
              \\ PairCases_on x
              \\ simp_ [return_def]
              \\ irule valid_application_progress
              \\ gvs [valid_state_Exp, valid_state_Val]
              \\ qpat_x_assum (valid_cont _ (_ :: _)) mp_tac
              \\ simp_ [Once valid_cont_cases]
              \\ strip_tac
              \\ gvs [EVERY_REVERSE])
          \\ Cases_on o
          >- (simp_ [return_def]
              \\ simp_ [valid_state_Val, valid_state_Exp, valid_state_Exception]
              \\ simp_ [Once valid_cont_cases]
              \\ gvs [valid_state_Exp, valid_state_Val]
              \\ qpat_x_assum (valid_cont _ (_ :: _)) mp_tac
              \\ simp_ [Once valid_cont_cases]
              \\ strip_tac
              \\ gvs [EVERY_REVERSE])
          \\ PairCases_on x
          \\ simp_ [return_def]
          \\ simp_ [valid_state_Val, valid_state_Exp, valid_state_Exception]
          \\ simp_ [Once valid_cont_cases]
          \\ gvs [valid_state_Exp, valid_state_Val]
          \\ qpat_x_assum (valid_cont _ (_ :: _)) mp_tac
          \\ simp_ [Once valid_cont_cases]
          \\ strip_tac
          \\ gvs [EVERY_REVERSE]))
  \\ simp_ [step_def]
  \\ simp_ [valid_state_Val, valid_state_Exp, valid_state_Exception])

/- HOL4: ∀st ks e st' ks' e'. $step (st,ks,e) = (st',ks',e') ∧ ¬terminating_state (st',ks',e') ⇒ ¬terminating_state (st,ks,e) -/
theorem terminating_direction (st : List store_entry) (ks : List (fmap mlstring Nat × cont)) (e : e_or_v) (st' : List store_entry) (ks' : List (fmap mlstring Nat × cont)) (e' : e_or_v) :
    step (st, ks, e) = (st', ks', e') ∧ ¬terminating_state (st', ks', e') → ¬terminating_state (st, ks, e) := by
  hol4 ⟨st ks e st' ks' e'⟩ (simp_ [terminating_state_def]
  \\ rpt strip_tac
  \\ gvs [step_def, return_def])

/- HOL4: ∀n st ks e st' ks' e'.
    FUNPOW $step n (st,ks,e) = (st',ks',e') ∧ ¬terminating_state (st',ks',e') ⇒ ¬terminating_state (st,ks,e) -/
theorem terminating_direction_n (n : Nat) (st : List store_entry) (ks : List (fmap mlstring Nat × cont)) (e : e_or_v) (st' : List store_entry) (ks' : List (fmap mlstring Nat × cont)) (e' : e_or_v) :
    FUNPOW step n (st, ks, e) = (st', ks', e') ∧ ¬terminating_state (st', ks', e') → ¬terminating_state (st, ks, e) := by
  hol4 ⟨n st ks e st' ks' e'⟩ (Induct
  \\ simp_ [FUNPOW]
  \\ rpt gen_tac
  \\ strip_tac
  \\ hol_have (¬terminating_state (step (st, ks, e))) by_
       (first_x_assum (qspecl_then [(step (st, ks, e)).fst, (step (st, ks, e)).snd.fst, (step (st, ks, e)).snd.snd, st', ks', e'] mp_tac)
        \\ simp_ [])
  \\ irule terminating_direction
  \\ qexists_tac ((step (st, ks, e)).fst)
  \\ qexists_tac ((step (st, ks, e)).snd.fst)
  \\ qexists_tac ((step (st, ks, e)).snd.snd)
  \\ simp_ [])

/- HOL4: helper (the exp_size argument of scheme_divergence) -/
theorem Begin_neq (es : List exp) (e : exp) : (exp.Begin es e = e) = False := by
  apply propext
  refine ⟨fun h => ?_, False.elim⟩
  have h' := congrArg sizeOf h
  simp at h'

/- HOL4: helper (the exp_size argument of scheme_divergence) -/
theorem Letrec_neq (bs : List (mlstring × exp)) (e : exp) : (exp.Letrec bs e = e) = False := by
  apply propext
  refine ⟨fun h => ?_, False.elim⟩
  have h' := congrArg sizeOf h
  simp at h'

/- HOL4: helper (the size argument at the end of scheme_divergence) -/
theorem Throw_ks_neq (ks : List (fmap mlstring Nat × cont)) (env : fmap mlstring Nat) (vargs : List val) (es : List exp)
    (t : List (fmap mlstring Nat × cont)) : (ks = (env, cont.ApplyK (some (val.Throw ks, vargs)) es) :: t) = False := by
  apply propext
  refine ⟨fun h => ?_, False.elim⟩
  have h' := congrArg sizeOf h
  simp at h'
  omega

/- HOL4: ∀state st ks st' ks' state'.
    $step (st,ks,state) = (st',ks',state') ∧ ¬terminating_state (st,ks,state) ⇒ (st,ks,state) ≠ (st',ks',state') -/
theorem scheme_divergence (state : e_or_v) (st : List store_entry) (ks : List (fmap mlstring Nat × cont)) (st' : List store_entry) (ks' : List (fmap mlstring Nat × cont)) (state' : e_or_v) :
    step (st, ks, state) = (st', ks', state') ∧ ¬terminating_state (st, ks, state) → ¬(st, ks, state) = (st', ks', state') := by
  hol4 ⟨state st ks st' ks' state'⟩ (Cases
  \\ simp_ [terminating_state_def]
  >~ [(e_or_v.Exp _ _)]
  >- (Cases_on e
      \\ simp_ [step_def]
      \\ rpt CASE_TAC
      \\ rpt strip_tac
      \\ gvs [Begin_neq, Letrec_neq]
      \\ rpt (pairarg_tac
              \\ gvs []))
  >- (rpt gen_tac
      \\ Cases_on ks
      \\ simp_ [step_def]
      \\ PairCases_on h
      \\ Cases_on h1
      \\ simp_ [return_def]
      \\ rpt CASE_TAC
      \\ rpt strip_tac
      \\ gvs [application_def]
      \\ qpat_x_assum (_ = (_, _ :: _, _)) mp_tac
      \\ rpt CASE_TAC
      \\ rpt strip_tac
      \\ gvs [Throw_ks_neq]
      \\ rpt (pairarg_tac
              \\ gvs []))
  \\ simp_ [step_def])

/- HOL4: ∀p. static_scope ∅ p ⇒ valid_state [] [] (Exp FEMPTY p) -/
theorem statically_scoped_program_valid (p : exp) :
    static_scope EMPTY p → valid_state [] [] (e_or_v.Exp FEMPTY p) := by
  hol4 ⟨p⟩ (simp_ [valid_state_Exp, can_lookup_cases, FEVERY_FEMPTY]
  \\ simp_ [Once valid_cont_cases])

end scheme_semanticsProps
