import CakeML.Compiler.Backend.Semantics.WordProps
import CakeML.Compiler.Backend.WordAlloc
import CakeML.Compiler.Backend.RegAlloc.RegAlloc
import CakeML.Compiler.Backend.RegAlloc.Proofs.RegAllocProof
import CakeML.Compiler.Backend.RegAlloc.Proofs.LinearScanProof
import CakeML.Aux.M12PartA.Trees
import CakeML.Aux.M12PartA.Colour
import CakeML.Aux.M12PartA.Permutation
import CakeML.Aux.M12PartA.MoveSymmetry
import CakeML.Aux.M12PartA.PassFuel
import CakeML.Aux.M12PartA.ColourBridge
import CakeML.Aux.M12PartA.ColourAlloc
import CakeML.Aux.M12PartA.ColourCall
import CakeML.Aux.M12PartJ.Loop
import CakeML.Aux.M12PartJ.DeadMain
import CakeML.Aux.M12PartJ.SsaMain

open Classical
noncomputable section
namespace Aux.M12PartA
open HOL

theorem copy_lookup {α : Type} (moves : List (Nat × Nat))
    (src dst : HOL.num_map α) (d : α) (hd : (moves.map Prod.fst).Nodup)
    (k r : Nat) (hm : (k,r) ∈ moves) :
    sptree.lookup k (sptree.alist_insert (moves.map Prod.fst)
      (moves.map (fun p => (sptree.lookup p.2 src).getD d)) dst) =
      some ((sptree.lookup r src).getD d) := by
  induction moves with
  | nil => cases hm
  | cons p moves ih =>
      obtain ⟨hn,hd⟩ := List.nodup_cons.mp hd
      rcases List.mem_cons.mp hm with he | hm
      · cases he
        exact Aux.lookup_insert_same _ _ _
      · have hne : k ≠ p.1 := by
          intro he
          exact hn (he ▸ List.mem_map.mpr ⟨(k,r),hm,rfl⟩)
        simp only [List.map_cons,sptree.alist_insert,Aux.lookup_insert,if_neg hne]
        exact ih hd hm

theorem max_eq (a b : Nat) : HOL.MAX a b = max a b := by
  unfold HOL.MAX
  split <;> omega

theorem max3_eq (a b c : Nat) : misc.max3 a b c = max a (max b c) := by
  unfold misc.max3
  split <;> split <;> omega

theorem zip_projections {α β : Type} (ls : List (α × β)) :
    List.zip (ls.map Prod.fst) (ls.map Prod.snd) = ls := by
  induction ls with
  | nil => rfl
  | cons p ls ih => cases p; simp [ih]

theorem pairs_ext {α β : Type} (xs ys : List (α × β))
    (hf : xs.map Prod.fst = ys.map Prod.fst)
    (hs : xs.map Prod.snd = ys.map Prod.snd) : xs = ys := by
  rw [← zip_projections xs,hf,hs,zip_projections]

theorem zip_maps {α β γ : Type} (xs : List α) (f : α → β) (g : α → γ) :
    List.zip (xs.map f) (xs.map g) = xs.map (fun x => (f x,g x)) := by
  induction xs <;> simp_all

theorem raw_mem_iff {α : Type} (x : α) (ls : List α) : List.Mem x ls ↔ x ∈ ls := by
  induction ls with
  | nil => constructor <;> intro h <;> cases h
  | cons a ls ih =>
      constructor
      · intro h
        cases h with
        | head => simp
        | tail _ ht => exact List.mem_cons_of_mem a (ih.mp ht)
      · intro h
        rcases List.mem_cons.mp h with rfl | ht
        · exact .head _
        · exact .tail _ (ih.mpr ht)

theorem domain_insert {α : Type} (n : Nat) (v : α) (t : num_map α) :
    sptree.domain (sptree.insert n v t) = INSERT n (sptree.domain t) := by
  funext k
  apply propext
  simp only [Aux.domain_iff, Aux.lookup_insert, INSERT]
  by_cases h : k = n <;> simp [h]

theorem domain_insert_present {α : Type} (t : num_map α) (k : Nat) (v w : α)
    (hw : sptree.lookup k t = some w) : sptree.domain (sptree.insert k v t) = sptree.domain t := by
  rw [domain_insert]
  funext n
  apply propext
  constructor
  · rintro (rfl | hn)
    · exact (Aux.domain_iff _ _).mpr ⟨w,hw⟩
    · exact hn
  · exact Or.inr

theorem domain_union {α : Type} (s t : num_map α) :
    sptree.domain (sptree.union s t) = UNION (sptree.domain s) (sptree.domain t) := by
  funext k
  apply propext
  simp only [UNION, Aux.domain_iff, Aux.lookup_union]
  cases sptree.lookup k s <;> simp

theorem domain_inter {α β : Type} (s : num_map α) (t : num_map β) :
    sptree.domain (sptree.inter s t) = INTER (sptree.domain s) (sptree.domain t) := by
  funext k
  apply propext
  simp only [INTER, Aux.domain_iff, Aux.lookup_inter]
  cases sptree.lookup k t <;> simp

theorem lookup_alist_prefix {α : Type} (a : List Nat) (b : List α)
    (ns : List Nat) (vs : List α) (rest : num_map α) (k : Nat)
    (hl : a.length = b.length) (hk : k ∉ a) :
    sptree.lookup k (sptree.alist_insert (a ++ ns) (b ++ vs) rest) =
      sptree.lookup k (sptree.alist_insert ns vs rest) := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons n a ih =>
      cases b with
      | nil => simp at hl
      | cons v b =>
          simp only [List.cons_append, sptree.alist_insert, Aux.lookup_insert]
          rw [if_neg (fun he => hk (by simp [he]))]
          exact ih b (by simpa using hl) (fun h => hk (by simp [h]))

theorem domain_fromAList {α : Type} (xs : List (Nat × α)) :
    sptree.domain (sptree.fromAList xs) = LIST_TO_SET (xs.map Prod.fst) := by
  induction xs with
  | nil => funext n; apply propext; simp [sptree.fromAList, sptree.domain, LIST_TO_SET, EMPTY]
  | cons p ps ih =>
      simp only [sptree.fromAList, domain_insert, ih, List.map_cons]
      funext n
      apply propext
      simp [INSERT, LIST_TO_SET]

theorem keys_every {α : Type} (t : num_map α) (P : Nat → Prop) :
    EVERY P ((sptree.toAList t).map Prod.fst) ↔ ∀ n, sptree.domain t n → P n := by
  rw [Aux.EVERY_iff]
  change (∀ n, LIST_TO_SET ((sptree.toAList t).map Prod.fst) n → P n) ↔ _
  rw [keys_domain]

theorem lookup_alist_absent {α : Type} (ns : List Nat) (vs : List α) (t : num_map α)
    (k : Nat) (hk : ¬ k ∈ ns) :
    sptree.lookup k (sptree.alist_insert ns vs t) = sptree.lookup k t := by
  induction ns generalizing vs t with
  | nil => rfl
  | cons n ns ih =>
      cases vs with
      | nil => rfl
      | cons v vs =>
          simp only [sptree.alist_insert]
          rw [Aux.lookup_insert, if_neg (fun h => hk (by simp [h]))]
          exact ih vs t (fun h => hk (by simp [h]))

theorem alist_domain_subset {α : Type} (ns : List Nat) (vs : List α) (t : num_map α)
    (X : HOL.set Nat) (ht : HOL.SUBSET (sptree.domain t) X)
    (hn : ∀ n ∈ ns, X n) : HOL.SUBSET (sptree.domain (sptree.alist_insert ns vs t)) X := by
  induction ns generalizing vs with
  | nil => exact ht
  | cons n ns ih =>
      cases vs with
      | nil => exact ht
      | cons v vs =>
          intro k hk
          rw [sptree.alist_insert,domain_insert] at hk
          rcases hk with rfl | hk
          · exact hn k (by simp)
          · exact ih vs (fun k hk => hn k (by simp [hk])) k hk

theorem read_alist {α C F : Type} (ns : List Nat) (vs : List (wordSem.word_loc α))
    (st : wordSem.state α C F) (rest : num_map (wordSem.word_loc α))
    (hd : ns.Nodup) (hl : ns.length = vs.length)
    (hr : ∀ n ∈ ns, sptree.lookup n st.locals = sptree.lookup n (sptree.alist_insert ns vs rest)) :
    wordSem.get_vars ns st = some vs := by
  induction ns generalizing vs with
  | nil => cases vs <;> simp_all [wordSem.get_vars]
  | cons n ns ih =>
      cases vs with
      | nil => simp at hl
      | cons v vs =>
          have hd' := List.nodup_cons.mp hd
          have hh := hr n (by simp)
          simp only [sptree.alist_insert, Aux.lookup_insert_same] at hh
          have ht : wordSem.get_vars ns st = some vs := by
            apply ih vs hd'.2 (by simpa using hl)
            intro k hk
            have hne : k ≠ n := by intro he; exact hd'.1 (he ▸ hk)
            simpa only [sptree.alist_insert, Aux.lookup_insert, if_neg hne] using hr k (by simp [hk])
          simp [wordSem.get_vars, wordSem.get_var, hh, ht]

theorem forced_append (fuel : Nat) (c : asm.asm_config) (p : wordLang.prog)
    (xs ys : List (Nat × Nat)) :
    word_alloc.get_forced_fuel fuel c p (xs ++ ys) = word_alloc.get_forced_fuel fuel c p xs ++ ys := by
  induction fuel generalizing p xs with
  | zero => rfl
  | succ fuel ih =>
      cases p with
      | Inst i =>
          cases i with
          | Arith a =>
              cases a <;> simp [word_alloc.get_forced_fuel, List.append_assoc]
              all_goals repeat' first | split | simp_all [List.append_assoc]
          | FP fp => cases fp <;> simp [word_alloc.get_forced_fuel, List.append_assoc]
          | _ => rfl
      | Call ret dest args h =>
          cases ret with
          | none => rfl
          | some q =>
              obtain ⟨vs,ns,p,a,b⟩ := q
              cases h with
              | none => exact ih p xs
              | some q => obtain ⟨v,q,a,b⟩ := q; simp only [word_alloc.get_forced_fuel, ih]
      | _ => simp only [word_alloc.get_forced_fuel, ih]

theorem forced_distinct (fuel : Nat) (c : asm.asm_config) (p : wordLang.prog)
    (xs : List (Nat × Nat)) (hx : EVERY (fun p => p.1 ≠ p.2) xs) :
    EVERY (fun p => p.1 ≠ p.2) (word_alloc.get_forced_fuel fuel c p xs) := by
  induction fuel generalizing p xs with
  | zero => exact hx
  | succ fuel ih =>
      cases p with
      | Inst i =>
          cases i with
          | Arith a =>
              cases a <;> simp only [word_alloc.get_forced_fuel]
              all_goals repeat' first | split | exact hx | (simp_all [EVERY, Aux.EVERY_iff])
          | FP fp =>
              cases fp <;> simp only [word_alloc.get_forced_fuel]
              all_goals repeat' first | split | exact hx | (simp_all [EVERY, Aux.EVERY_iff])
          | _ => exact hx
      | Call ret dest args h =>
          cases ret with
          | none => exact hx
          | some q =>
              obtain ⟨vs,ns,p,a,b⟩ := q
              cases h with
              | none => exact ih p xs hx
              | some q => obtain ⟨v,q,a,b⟩ := q; exact ih q _ (ih p xs hx)
      | _ => first | exact ih _ _ (ih _ xs hx) | exact ih _ xs hx | exact hx

theorem el_map {α β : Type} [Nonempty α] [Nonempty β] (ls : List α) (f : α → β)
    (i : Nat) (h : i < ls.length) : EL i (ls.map f) = f (EL i ls) := by
  rw [Aux.EL_eq _ _ (by simpa), Aux.EL_eq _ _ h]
  simp

theorem rearrange_mem {α : Type} [Nonempty α] (f : Nat → Nat) (ls : List α) (x : α) :
    x ∈ wordSem.list_rearrange f ls ↔ x ∈ ls := by
  unfold wordSem.list_rearrange
  split
  next h =>
    rw [Aux.GENLIST_eq]
    constructor
    · intro hm
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
      have hb := h.1.1 i (List.mem_range.mp hi)
      rw [Aux.EL_eq _ _ hb]
      exact List.getElem_mem _
    · intro hm
      obtain ⟨j, hj, hx⟩ := List.mem_iff_getElem.mp hm
      obtain ⟨i, hi, he⟩ := h.2.2 j hj
      apply List.mem_map.mpr
      refine ⟨i, List.mem_range.mpr hi, ?_⟩
      rw [he, Aux.EL_eq _ _ hj]
      exact hx
  next => rfl

theorem foldi_length {α : Type} (t : spt α) (i : Nat) (acc : List (Nat × α)) :
    (sptree.foldi (fun k v a => (k, v) :: a) i acc t).length = sptree.size t + acc.length := by
  induction t generalizing i acc <;> simp_all [sptree.foldi, sptree.size] <;> omega

theorem size_zero_domain {α : Type} (t : spt α) (h : sptree.size t = 0) :
    sptree.domain t = EMPTY := by
  induction t with
  | LN => rfl
  | LS a => simp [sptree.size] at h
  | BN a b iha ihb =>
      have ha : sptree.size a = 0 := by simp only [sptree.size] at h; omega
      have hb : sptree.size b = 0 := by simp only [sptree.size] at h; omega
      funext k
      simp [sptree.domain, iha ha, ihb hb, UNION, IMAGE, EMPTY]
  | BS a v b iha ihb => simp [sptree.size] at h

theorem alookup_zip_remap {α β γ : Type} (ls : List α) (vs : List γ) (f : α → β) (n : α)
    (h : ∀ x ∈ ls, f x = f n ↔ x = n) :
    ALOOKUP (List.zip (ls.map f) vs) (f n) = ALOOKUP (List.zip ls vs) n := by
  induction ls generalizing vs with
  | nil => simp [ALOOKUP]
  | cons a ls ih =>
      cases vs with
      | nil => simp [ALOOKUP]
      | cons v vs =>
          simp only [List.map_cons, List.zip_cons_cons, ALOOKUP]
          rw [h a (by simp)]
          by_cases he : a = n
          · simp [he]
          · simp only [he, ↓reduceIte]
            exact ih vs (fun x hx => h x (by simp [hx]))

theorem zip_mem_left {α β : Type} (ls : List α) (vs : List β) (x : α) (y : β)
    (h : (x, y) ∈ List.zip ls vs) : x ∈ ls := by
  induction ls generalizing vs with
  | nil => simp at h
  | cons a ls ih =>
      cases vs with
      | nil => simp at h
      | cons v vs =>
          simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩ | ht
          · simp
          · exact List.mem_cons_of_mem _ (ih vs ht)

theorem map_nodup {α β : Type} (xs : List α) (f : α → β) (hd : xs.Nodup)
    (hi : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      obtain ⟨ha,hd⟩ := List.nodup_cons.mp hd
      apply List.nodup_cons.mpr
      constructor
      · intro hm
        obtain ⟨b,hb,he⟩ := List.mem_map.mp hm
        exact ha (hi b (by simp [hb]) a (by simp) he ▸ hb)
      · exact ih hd (fun a ha b hb => hi a (by simp [ha]) b (by simp [hb]))

theorem colour_double (col : num_map Nat) (n : Nat) :
    word_alloc.total_colour col n = 2 * reg_alloc.sp_default col n := by
  cases h : sptree.lookup n col with
  | some v => simp [word_alloc.total_colour, reg_alloc.sp_default, h]
  | none =>
      simp only [word_alloc.total_colour, reg_alloc.sp_default, h]
      by_cases hp : reg_alloc.is_phy_var n
      · simp only [if_pos hp]
        unfold reg_alloc.is_phy_var at hp
        omega
      · simp [hp]

theorem force_rename_append {α : Type} (xs ys : List (Nat × α)) (t : num_map α) :
    word_alloc.force_rename (xs ++ ys) t = word_alloc.force_rename ys (word_alloc.force_rename xs t) := by
  induction xs generalizing t with
  | nil => rfl
  | cons p ps ih => simpa [word_alloc.force_rename] using ih (sptree.insert p.1 p.2 t)

theorem insert_const_comm {α : Type} (v : α) (a b : Nat) (t : num_map α) :
    sptree.insert a v (sptree.insert b v t) = sptree.insert b v (sptree.insert a v t) := by
  induction a using Nat.strongRecOn generalizing b t with
  | ind a ih =>
      rcases Aux.key_cases a with rfl | ⟨a,rfl⟩ | ⟨a,rfl⟩ <;>
        rcases Aux.key_cases b with rfl | ⟨b,rfl⟩ | ⟨b,rfl⟩
      all_goals cases t <;> simp only [Aux.insert_zero,Aux.insert_odd,Aux.insert_even]
      all_goals first | rfl | (congr 1; apply ih; omega)

theorem every_exp_mono (e : wordLang.exp) : ∀ (P Q : Nat → Prop),
    wordLang.every_var_exp P e → (∀ x, P x → Q x) → wordLang.every_var_exp Q e := by
  induction e using wordLang.exp.rec
    (motive_2 := fun es => ∀ (P Q : Nat → Prop),
      (∀ e ∈ es, wordLang.every_var_exp P e) → (∀ x, P x → Q x) →
        ∀ e ∈ es, wordLang.every_var_exp Q e) with
  | Const w => intros; simp [wordLang.every_var_exp]
  | Var n =>
      intro P Q h hm
      simp only [wordLang.every_var_exp] at h ⊢
      exact hm n h
  | Lookup n => intros; simp [wordLang.every_var_exp]
  | Load e ih => simpa only [wordLang.every_var_exp] using ih
  | Op op es ih => simpa only [wordLang.every_var_exp] using ih
  | Shift sh e1 e2 ih1 ih2 =>
      intro P Q h hm
      simp only [wordLang.every_var_exp] at h ⊢
      exact ⟨ih1 P Q h.1 hm, ih2 P Q h.2 hm⟩
  | nil P Q h hm e he => cases he
  | cons e es ih1 ih2 P Q h hm x hx =>
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ih1 P Q (h x (by simp)) hm
      · exact ih2 P Q (fun y hy => h y (by simp [hy])) hm x hx

open wordLang

theorem every_inst_mono (bits : Nat) (inst : asm.inst) (P Q : Nat → Prop)
    (hp : every_var_inst bits P inst) (hf : ∀ x, P x → Q x) : every_var_inst bits Q inst := by
  have himm (ri : asm.reg_imm) (h : every_var_imm P ri) : every_var_imm Q ri := by
    cases ri <;> simp_all [every_var_imm]
  cases inst with
  | Arith a =>
      cases a <;> simp only [every_var_inst] at hp ⊢ <;> grind only
  | Mem m r a =>
      cases a; cases m <;> simp only [every_var_inst] at hp ⊢ <;> grind only
  | FP fp =>
      by_cases hb : bits = 64 <;> cases fp <;> simp only [every_var_inst,hb,↓reduceIte] at hp ⊢ <;> grind only
  | _ => simp only [every_var_inst] at hp ⊢ <;> grind only

theorem every_vars_mono (bits : Nat) (prog : wordLang.prog) (P Q : Nat → Prop)
    (hp : every_var bits P prog) (hf : ∀ x, P x → Q x) : every_var bits Q prog := by
  have hlist (ls : List Nat) (h : HOL.EVERY P ls) : HOL.EVERY Q ls := by
    simp only [Aux.EVERY_iff] at h ⊢
    exact fun n hn => hf n (h n hn)
  have hnames (ns : wordLang.cutsets) (h : every_name P ns) : every_name Q ns :=
    ⟨hlist _ h.1,hlist _ h.2⟩
  have he (e : wordLang.exp) (h : every_var_exp P e) := every_exp_mono e P Q h hf
  have hi (i : asm.inst) (h : every_var_inst bits P i) := every_inst_mono bits i P Q h hf
  have himm (ri : asm.reg_imm) (h : every_var_imm P ri) : every_var_imm Q ri := by
    cases ri <;> simp_all [every_var_imm]
  cases prog with
  | MustTerminate p => exact every_vars_mono bits p P Q hp hf
  | Seq p q => exact ⟨every_vars_mono bits p P Q hp.1 hf,every_vars_mono bits q P Q hp.2 hf⟩
  | If c n ri p q =>
      exact ⟨hf n hp.1,himm ri hp.2.1,every_vars_mono bits p P Q hp.2.2.1 hf,
        every_vars_mono bits q P Q hp.2.2.2 hf⟩
  | Loop ns p es => exact ⟨hlist _ hp.1,every_vars_mono bits p P Q hp.2.1 hf,hlist _ hp.2.2⟩
  | Call ret dest args handler =>
      cases hret : ret with
      | none =>
          simp only [hret] at hp
          exact ⟨hlist args hp.1,trivial⟩
      | some ret =>
          simp only [hret] at hp
          obtain ⟨vs,ns,p,a,b⟩ := ret
          cases hhandler : handler with
          | none =>
              simp only [hhandler] at hp
              exact ⟨hlist args hp.1,hlist vs hp.2.1,hnames ns hp.2.2.1,
              every_vars_mono bits p P Q hp.2.2.2.1 hf,trivial⟩
          | some handler =>
              simp only [hhandler] at hp
              obtain ⟨v,q,c,d⟩ := handler
              exact ⟨hlist args hp.1,hlist vs hp.2.1,hnames ns hp.2.2.1,
                every_vars_mono bits p P Q hp.2.2.2.1 hf,hf v hp.2.2.2.2.1,
                every_vars_mono bits q P Q hp.2.2.2.2.2 hf⟩
  | _ =>
      simp only [every_var] at hp ⊢
      all_goals first | trivial | grind only
termination_by structural prog

theorem max_list_bound (ls : List Nat) (n : Nat) : HOL.MAX_LIST ls ≤ n ↔ HOL.EVERY (fun x => x ≤ n) ls := by
  induction ls with
  | nil => simp [HOL.MAX_LIST,HOL.EVERY]
  | cons a ls ih =>
      simp only [HOL.MAX_LIST,max_eq,Nat.max_le,Aux.EVERY_iff,List.mem_cons,
        forall_eq_or_imp] at ih ⊢
      exact and_congr_right (fun _ => ih)

end Aux.M12PartA

namespace word_allocProof
open HOL wordLang wordSem wordProps wordConvs reg_alloc
open word_alloc

/- HOL4: hide x = x -/
def hide {α : Type} (x : α) := x

/- HOL4:
  (colouring_ok bits f (Seq s1 s2) live lt =
    let s2_live = get_live bits s2 live lt in
    let s1_live = get_live bits s1 s2_live lt in
      INJ f (domain s1_live) UNIV ∧
      colouring_ok bits f s2 live lt ∧ colouring_ok bits f s1 s2_live lt) ∧
  (colouring_ok bits f (If cmp r1 ri e2 e3) live lt =
    let e2_live = get_live bits e2 live lt in
    let e3_live = get_live bits e3 live lt in
    let union_live = union e2_live e3_live in
    let merged = case ri of Reg r2 => insert r2 () (insert r1 () union_live)
                      | _ => insert r1 () union_live in
      INJ f (domain merged) UNIV ∧
      colouring_ok bits f e2 live lt ∧ colouring_ok bits f e3 live lt) ∧
  (colouring_ok bits f (Call(SOME(v,cutset,ret_handler,l1,l2))dest args h) live lt =
    let args_set = numset_list_insert args LN in
    let all_names = union (SND cutset) (FST cutset) in
    INJ f (domain (union all_names args_set)) UNIV ∧
    INJ f (domain (numset_list_insert v all_names )) UNIV ∧
    colouring_ok bits f ret_handler live lt ∧
    (case h of
    | NONE => T
    | SOME(v,prog,l1,l2) =>
        INJ f (domain (insert v () all_names)) UNIV ∧
        colouring_ok bits f prog live lt)) ∧
  (colouring_ok bits f (MustTerminate p) live lt =
    colouring_ok bits f p live lt) ∧
  (colouring_ok bits f (Loop names body exit_names) live lt =
    (INJ f (domain names) UNIV ∧
    INJ f (domain exit_names) UNIV ∧
    colouring_ok bits f body names ((names,exit_names)::lt))) ∧
  (colouring_ok bits f prog live lt =
    let lset = get_live bits prog live lt in
    let iset = union (get_writes bits prog) live in
      INJ f (domain lset) UNIV ∧ INJ f (domain iset) UNIV) -/
def colouring_ok {α : Type} (bits : Nat) (f : Nat → α) : wordLang.prog → HOL.num_set → List (HOL.num_set × HOL.num_set) → Prop
  | .Seq p q, live, lt => let lq := get_live bits q live lt; let lp := get_live bits p lq lt; HOL.INJ f (sptree.domain lp) HOL.UNIV ∧ colouring_ok bits f q live lt ∧ colouring_ok bits f p lq lt
  | .If cmp r ri p q, live, lt => let l1 := get_live bits p live lt; let l2 := get_live bits q live lt; let u := sptree.union l1 l2; let m := match ri with | .Reg r2 => sptree.insert r2 () (sptree.insert r () u) | .Imm _ => sptree.insert r () u; HOL.INJ f (sptree.domain m) HOL.UNIV ∧ colouring_ok bits f p live lt ∧ colouring_ok bits f q live lt
  | .MustTerminate p, live, lt => colouring_ok bits f p live lt
  | .Loop names body exits, live, lt => HOL.INJ f (sptree.domain names) HOL.UNIV ∧ HOL.INJ f (sptree.domain exits) HOL.UNIV ∧ colouring_ok bits f body names ((names,exits)::lt)
  | .Call (some (vs, cuts, ret, l1, l2)) _ args h, live, lt =>
      let all := sptree.union cuts.2 cuts.1
      HOL.INJ f (sptree.domain (sptree.union all (numset_list_insert args HOL.LN))) HOL.UNIV ∧ HOL.INJ f (sptree.domain (numset_list_insert vs all)) HOL.UNIV ∧ colouring_ok bits f ret live lt ∧ match h with | none => True | some (v,p,_,_) => HOL.INJ f (sptree.domain (sptree.insert v () all)) HOL.UNIV ∧ colouring_ok bits f p live lt
  | p, live, lt => let lset := get_live bits p live lt; let iset := sptree.union (get_writes bits p) live; HOL.INJ f (sptree.domain lset) HOL.UNIV ∧ HOL.INJ f (sptree.domain iset) HOL.UNIV

/- HOL4: word_state_eq_rel (s:('a,'c,'ffi) wordSem$state) (t:('a,'c,'ffi) wordSem$state) ⇔
  t.fp_regs = s.fp_regs ∧
  t.store = s.store ∧
  t.locals_size = s.locals_size /\
  t.stack = s.stack ∧
  t.stack_limit = s.stack_limit /\
  t.stack_max = s.stack_max /\
  t.stack_size = s.stack_size /\
  t.memory = s.memory ∧
  t.mdomain = s.mdomain ∧
  t.sh_mdomain = s.sh_mdomain ∧
  t.gc_fun = s.gc_fun ∧
  t.handler = s.handler ∧
  t.clock = s.clock ∧
  t.code = s.code ∧
  t.ffi = s.ffi ∧
  t.be = s.be ∧
  t.termdep = s.termdep ∧
  t.compile = s.compile ∧
  t.compile_oracle = s.compile_oracle ∧
  t.code_buffer = s.code_buffer ∧
  t.data_buffer = s.data_buffer ∧
  t.ptr_eq_oracle = s.ptr_eq_oracle ∧
  t.ptr_eq_rel = s.ptr_eq_rel -/
def word_state_eq_rel {α C F : Type} (s t : wordSem.state α C F) : Prop :=
  t.fp_regs = s.fp_regs ∧ t.store = s.store ∧ t.locals_size = s.locals_size ∧ t.stack = s.stack ∧
  t.stack_limit = s.stack_limit ∧ t.stack_max = s.stack_max ∧ t.stack_size = s.stack_size ∧
  t.memory = s.memory ∧ t.mdomain = s.mdomain ∧ t.sh_mdomain = s.sh_mdomain ∧ t.gc_fun = s.gc_fun ∧
  t.handler = s.handler ∧ t.clock = s.clock ∧ t.code = s.code ∧ t.ffi = s.ffi ∧ t.be = s.be ∧ t.termdep = s.termdep
  ∧ t.compile = s.compile ∧ t.compile_oracle = s.compile_oracle ∧ t.code_buffer = s.code_buffer ∧ t.data_buffer = s.data_buffer ∧ t.ptr_eq_oracle = s.ptr_eq_oracle ∧ t.ptr_eq_rel = s.ptr_eq_rel

/- HOL4: strong_locals_rel f ls slocs tlocs ⇔ ∀n v. n ∈ ls ∧ lookup n slocs = SOME v ⇒ lookup (f n) tlocs = SOME v -/
def strong_locals_rel {α : Type} (f : Nat → Nat) (ls : HOL.set Nat) (slocs tlocs : HOL.num_map α) : Prop :=
  ∀ n v, ls n → sptree.lookup n slocs = some v → sptree.lookup (f n) tlocs = some v

theorem _root_.Aux.M12PartA.cut_names_identity {α β : Type} (names : HOL.num_map β)
    (s t x : HOL.num_map α) (hr : strong_locals_rel (fun n => n) (sptree.domain names) s t)
    (he : cut_names names s = some x) : cut_names names t = some x := by
  unfold cut_names at he ⊢
  split at he
  next hs =>
    have ht : HOL.SUBSET (sptree.domain names) (sptree.domain t) := by
      intro n hn
      obtain ⟨v, hv⟩ := (Aux.mem_domain _ _).mp (hs n hn)
      exact (Aux.mem_domain _ _).mpr ⟨v, hr n v hn hv⟩
    rw [if_pos ht]
    cases he
    congr 1
    apply Aux.M12PartA.tree_ext (Aux.M12PartA.wf_inter _ _) (Aux.M12PartA.wf_inter _ _)
    intro n
    rw [Aux.lookup_inter, Aux.lookup_inter]
    cases hn : sptree.lookup n names with
    | none => rfl
    | some v =>
        have hnd := (Aux.mem_domain _ _).mpr ⟨v, hn⟩
        obtain ⟨w, hw⟩ := (Aux.mem_domain _ _).mp (hs n hnd)
        exact (hr n w hnd hw).trans hw.symm
  next => cases he

/- HOL4: even_starting_locals (locs:'a word_loc num_map) ⇔
    ∀x. x ∈ domain locs ⇒ is_phy_var x -/
def even_starting_locals {α : Type} (locs : HOL.num_map (word_loc α)) : Prop := ∀ x, sptree.domain locs x → is_phy_var x

/- HOL4: live_store_rel nlive sstore tstore ⇔ ∀n. n ∉ set nlive ⇒ FLOOKUP sstore n = FLOOKUP tstore n -/
def live_store_rel {κ α : Type} (nlive : List κ) (sstore tstore : HOL.fmap κ α) : Prop :=
  ∀ n, ¬ List.Mem n nlive → HOL.FLOOKUP sstore n = HOL.FLOOKUP tstore n

/- HOL4:
  (nlive_store nlive
    (Op _ ls) ⇔
      EVERY (nlive_store nlive) ls) ∧
  (nlive_store nlive (Lookup s) ⇔
    s ∉ set nlive) ∧
  (nlive_store nlive (Load e) ⇔
    nlive_store nlive e) ∧
  (nlive_store nlive (Shift _ e1 e2) ⇔
    nlive_store nlive e1 ∧ nlive_store nlive e2) ∧
  (nlive_store nlive _ ⇔ T) -/
def nlive_store (nlive : List stackLang.store_name) : wordLang.exp → Prop
  | .Op _ ls => ∀ e, e ∈ ls → nlive_store nlive e
  | .Lookup s => ¬ List.Mem s nlive
  | .Load e => nlive_store nlive e
  | .Shift _ e1 e2 => nlive_store nlive e1 ∧ nlive_store nlive e2
  | _ => True

/- HOL4: ssa_locals_rel na ssa st_locs cst_locs =
  ((∀x y. lookup x ssa = SOME y ⇒ y ∈ domain cst_locs) ∧
  (∀x y. lookup x st_locs = SOME y ⇒
    x ∈ domain ssa ∧
    lookup (THE (lookup x ssa)) cst_locs = SOME y ∧
    (is_alloc_var x ⇒ x < na))) -/
def ssa_locals_rel {α : Type} (na : Nat) (ssa : HOL.num_map Nat) (st_locs cst_locs : HOL.num_map α) : Prop :=
  (∀ x y, sptree.lookup x ssa = some y → sptree.domain cst_locs y) ∧
  (∀ x y, sptree.lookup x st_locs = some y → sptree.domain ssa x ∧
    (sptree.lookup x ssa).bind (fun z => sptree.lookup z cst_locs) = some y ∧
    (is_alloc_var x → x < na))

/- HOL4: ssa_map_ok na ssa = ∀x y. lookup x ssa = SOME y ⇒ ¬is_phy_var y ∧ y < na -/
def ssa_map_ok (na : Nat) (ssa : HOL.num_map Nat) : Prop := ∀ x y, sptree.lookup x ssa = some y → ¬ is_phy_var y ∧ y < na

theorem _root_.Aux.M12PartA.ssa_target_congr {α : Type} {na : Nat}
    {ssa : HOL.num_map Nat} {src tgt tgt' : HOL.num_map α}
    (h : ssa_locals_rel na ssa src tgt)
    (he : ∀ x y, sptree.lookup x ssa = some y → sptree.lookup y tgt' = sptree.lookup y tgt) :
    ssa_locals_rel na ssa src tgt' := by
  constructor
  · intro x y hy
    obtain ⟨v, hv⟩ := (Aux.mem_domain _ _).mp (h.1 x y hy)
    exact (Aux.mem_domain _ _).mpr ⟨v, (he x y hy).trans hv⟩
  · intro x y hy
    obtain ⟨hd, hb, hp⟩ := h.2 x y hy
    obtain ⟨v, hv⟩ := (Aux.mem_domain _ _).mp hd
    refine ⟨hd, ?_, hp⟩
    simpa [hv, he x v hv] using hb

/- HOL4: lt_ok lt ⇔
    EVERY (λ(tgt_ssa, names, exit_names).
      INJ (option_lookup tgt_ssa) (domain names) UNIV ∧
      INJ (option_lookup tgt_ssa) (domain exit_names) UNIV) lt -/
def lt_ok {α β : Type} (lt : List (HOL.num_map Nat × HOL.num_map α × HOL.num_map β)) : Prop :=
  ∀ (tgt_ssa : HOL.num_map Nat) (names : HOL.num_map α) (exit_names : HOL.num_map β),
    (tgt_ssa, names, exit_names) ∈ lt →
      (∀ x y, sptree.domain names x → sptree.domain names y →
        option_lookup tgt_ssa x = option_lookup tgt_ssa y → x = y) ∧
      (∀ x y, sptree.domain exit_names x → sptree.domain exit_names y →
        option_lookup tgt_ssa x = option_lookup tgt_ssa y → x = y)

/- HOL4: ∀s x. s ⊆ x INSERT s -/
theorem SUBSET_OF_INSERT {α : Type} : ∀ (s : HOL.set α) (x : α), HOL.SUBSET s (HOL.INSERT x s) := by
  intro s x y hy
  exact Or.inr hy
/- HOL4: ∀f A B. INJ f (A ∪ B) UNIV ⇒ INJ f A UNIV ∧ INJ f B UNIV -/
theorem INJ_UNION {α β : Type} (f : α → β) (A B : HOL.set α) : HOL.INJ f (HOL.UNION A B) HOL.UNIV → HOL.INJ f A HOL.UNIV ∧ HOL.INJ f B HOL.UNIV := by
  intro h
  rcases h with ⟨hmem, hinj⟩
  constructor
  · constructor
    · intro x hx
      exact hmem x (Or.inl hx)
    · intro x y hx hy he
      exact hinj x y (Or.inl hx) (Or.inl hy) he
  · constructor
    · intro x hx
      exact hmem x (Or.inr hx)
    · intro x y hx hy he
      exact hinj x y (Or.inr hx) (Or.inr hy) he
/- HOL4: INJ f s' UNIV ∧ s ⊆ s' ⇒ INJ f s UNIV -/
theorem INJ_less {α β : Type} (f : α → β) (s s' : HOL.set α) : HOL.INJ f s' HOL.UNIV ∧ HOL.SUBSET s s' → HOL.INJ f s HOL.UNIV := by
  rintro ⟨h, hs⟩
  rcases h with ⟨hmem, hinj⟩
  exact ⟨fun x hx => hmem x (hs x hx), fun x y hx hy he => hinj x y (hs x hx) (hs y hy) he⟩
/- HOL4: LET f v ⇔ $! (S ($==> ∘ $= v) f) -/
theorem LET_FORALL_ELIM' {α : Type} (f : α → Prop) (v : α) : HOL.LET f v ↔ ∀ x, v = x → f x := by
  simp [HOL.LET]
/- HOL4: INJ f (s ∪ t) UNIV ⇒ IMAGE f (s DIFF t) = (IMAGE f s) DIFF (IMAGE f t) -/
theorem INJ_IMP_IMAGE_DIFF {α β : Type} (f : α → β) (s t : HOL.set α) : HOL.INJ f (HOL.UNION s t) HOL.UNIV → HOL.IMAGE f (HOL.DIFF s t) = HOL.DIFF (HOL.IMAGE f s) (HOL.IMAGE f t) := by
  intro hinj
  rcases hinj with ⟨_, hinj⟩
  funext y
  apply propext
  constructor
  · rintro ⟨x, rfl, hs, hnt⟩
    constructor
    · exact ⟨x, rfl, hs⟩
    · rintro ⟨z, hyz, ht⟩
      have hxz := hinj x z (Or.inl hs) (Or.inr ht) hyz
      exact hnt (hxz ▸ ht)
  · rintro ⟨⟨x, rfl, hs⟩, hnot⟩
    refine ⟨x, rfl, hs, ?_⟩
    intro ht
    apply hnot
    exact ⟨x, rfl, ht⟩
/- HOL4: INJ f (s ∪ {n}) UNIV ⇒ (IMAGE f s) DIFF {f n} = IMAGE f (s DIFF {n}) -/
theorem INJ_IMP_IMAGE_DIFF_single {α β : Type} (f : α → β) (s : HOL.set α) (n : α) : HOL.INJ f (HOL.UNION s (HOL.INSERT n HOL.EMPTY)) HOL.UNIV → HOL.DIFF (HOL.IMAGE f s) (HOL.INSERT (f n) HOL.EMPTY) = HOL.IMAGE f (HOL.DIFF s (HOL.INSERT n HOL.EMPTY)) := by
  intro h
  have hi : HOL.IMAGE f (HOL.INSERT n HOL.EMPTY) = HOL.INSERT (f n) HOL.EMPTY := by
    funext y
    apply propext
    simp [HOL.IMAGE, HOL.INSERT, HOL.EMPTY]
  rw [← hi]
  exact (INJ_IMP_IMAGE_DIFF f s (HOL.INSERT n HOL.EMPTY) h).symm
/- HOL4: ∀ls. ALL_DISTINCT (MAP f ls) ⇒ INJ f (set ls) UNIV -/
theorem INJ_ALL_DISTINCT_MAP {α β : Type} (f : α → β) : ∀ ls : List α, HOL.ALL_DISTINCT (List.map f ls) → HOL.INJ f (HOL.LIST_TO_SET ls) HOL.UNIV := by
  intro ls
  induction ls with
  | nil =>
      intro _
      exact ⟨by simp [HOL.LIST_TO_SET], by simp [HOL.LIST_TO_SET]⟩
  | cons a ls ih =>
      intro hd
      have htail : HOL.ALL_DISTINCT (List.map f ls) := hd.2
      have ih' := ih htail
      constructor
      · intro x hx
        trivial
      · intro x y hx hy hxy
        simp only [HOL.LIST_TO_SET, List.mem_cons] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · rfl
        · exfalso
          apply hd.1
          exact List.mem_map.2 ⟨y, hy, hxy.symm⟩
        · exfalso
          apply hd.1
          exact List.mem_map.2 ⟨x, hx, hxy⟩
        · exact ih'.2 x y hx hy hxy
/- HOL4: strong_locals_rel f s l1 l2 ∧ s ⊆ domain l1 ⇒ ∀v. v ∈ s ⇒ f v ∈ domain l2 -/
theorem strong_locals_rel_subset_domain {α : Type} (f : Nat → Nat) (s : HOL.set Nat) (l1 l2 : HOL.num_map α) : strong_locals_rel f s l1 l2 ∧ HOL.SUBSET s (sptree.domain l1) → ∀ v, s v → f v ∈ sptree.domain l2 := by
  rintro ⟨hrel, hsub⟩ v hv
  obtain ⟨x, hx⟩ := (Aux.mem_domain l1 v).mp (hsub v hv)
  exact (Aux.mem_domain l2 (f v)).mpr ⟨x, hrel v x hv hx⟩
/- HOL4: ∀ls locs. domain (numset_list_insert ls locs) = domain locs UNION set ls -/
theorem domain_numset_list_insert : ∀ ls locs, sptree.domain (numset_list_insert ls locs) = HOL.UNION (sptree.domain locs) (HOL.LIST_TO_SET ls) := by
  intro ls
  induction ls with
  | nil => intro locs; funext n; apply propext; simp [numset_list_insert, HOL.UNION, HOL.LIST_TO_SET]
  | cons a ls ih =>
      intro locs
      funext n
      apply propext
      have hi := congrFun (ih locs) n
      simp only [numset_list_insert, Aux.domain_iff, Aux.lookup_insert]
      by_cases h : n = a
      · subst n; simp [HOL.UNION, HOL.LIST_TO_SET]
      · simpa [h, HOL.UNION, HOL.LIST_TO_SET, List.mem_cons, Aux.domain_iff] using hi
/- HOL4: strong_locals_rel f live st.locals cst.locals ∧ n ∈ live ∧ get_var n st = SOME x ⇒ get_var (f n) cst = SOME x -/
theorem strong_locals_rel_get_var {α C F : Type} (f : Nat → Nat) (live : HOL.set Nat) (st : wordSem.state α C F) (cst : wordSem.state α C' F') (n : Nat) (x : word_loc α) : strong_locals_rel f live st.locals cst.locals ∧ n ∈ live ∧ get_var n st = some x → get_var (f n) cst = some x := by
  rintro ⟨h, hn, hx⟩
  exact h n x hn hx
/- HOL4: strong_locals_rel f live st.locals cst.locals ∧ (case n of Reg n => n ∈ live | _ => T) ∧ get_var_imm n st = SOME x ⇒ get_var_imm (apply_colour_imm f n) cst = SOME x -/
theorem strong_locals_rel_get_var_imm {α C F : Type} (f : Nat → Nat) (live : HOL.set Nat) (st : wordSem.state α C F) (cst : wordSem.state α C' F') (n : asm.reg_imm) (x : word_loc α) : strong_locals_rel f live st.locals cst.locals ∧ (match n with | .Reg n => n ∈ live | _ => True) ∧ get_var_imm n st = some x → get_var_imm (apply_colour_imm f n) cst = some x := by
  cases n with
  | Reg n => exact strong_locals_rel_get_var f live st cst n x
  | Imm w => exact fun h => h.2.2
/- HOL4: ∀ls y f live st cst. strong_locals_rel f live st.locals cst.locals ∧ (∀x. MEM x ls ⇒ x ∈ live) ∧ get_vars ls st = SOME y ⇒ get_vars (MAP f ls) cst = SOME y -/
theorem strong_locals_rel_get_vars {α C F : Type} : ∀ (ls : List Nat) (y : List (word_loc α)) (f : Nat → Nat) (live : HOL.set Nat) (st : wordSem.state α C F) (cst : wordSem.state α C' F'), strong_locals_rel f live st.locals cst.locals ∧ (∀ x, List.Mem x ls → x ∈ live) ∧ get_vars ls st = some y → get_vars (List.map f ls) cst = some y := by
  intro ls
  induction ls with
  | nil => intro y f live st cst h; simpa [get_vars] using h.2.2
  | cons a ls ih =>
      rintro y f live st cst ⟨hr, hl, he⟩
      cases ha : get_var a st <;> cases ht : get_vars ls st <;> simp [get_vars, ha, ht] at he
      subst y
      have ha' := hr a _ (hl a (.head _)) ha
      have ht' := ih _ f live st cst ⟨hr, fun x hx => hl x (.tail _ hx), ht⟩
      simp [get_vars, get_var, ha', ht']
/- HOL4: strong_locals_rel f (A ∪ B) t l ⇔ strong_locals_rel f A t l ∧ strong_locals_rel f B t l -/
theorem strong_locals_rel_UNION {α : Type} : strong_locals_rel f (HOL.UNION A B) t l ↔ strong_locals_rel f A t l ∧ strong_locals_rel f B t l := by
  unfold strong_locals_rel HOL.UNION
  constructor
  · intro h
    exact ⟨fun n v hn hv => h n v (Or.inl hn) hv, fun n v hn hv => h n v (Or.inr hn) hv⟩
  · rintro ⟨ha, hb⟩ n v hn hv
    rcases hn with hn | hn
    · exact ha n v hn hv
    · exact hb n v hn hv
/- HOL4: ∀ls a. MEM a ls ⇒ domain (get_live_exp a) ⊆ domain (big_union (MAP get_live_exp ls)) -/
theorem domain_big_union_subset : ∀ ls a, List.Mem a ls → HOL.SUBSET (sptree.domain (get_live_exp a)) (sptree.domain (big_union (List.map get_live_exp ls))) := by
  intro ls
  induction ls with
  | nil => intro a h; cases h
  | cons e es ih =>
      intro a ha n hn
      change sptree.domain (sptree.union (get_live_exp e) (big_union (es.map get_live_exp))) n
      rw [Aux.M12PartA.domain_union]
      cases ha with
      | head => exact Or.inl hn
      | tail _ ht => exact Or.inr (ih a ht n hn)
/- HOL4: ∀f names. domain (apply_nummap_key f names) = IMAGE f (domain names) -/
theorem apply_nummap_key_domain {α : Type} : ∀ (f : Nat → Nat) (names : HOL.num_map α), sptree.domain (apply_nummap_key f names) = HOL.IMAGE f (sptree.domain names) := by
  intro f names
  rw [apply_nummap_key, Aux.M12PartA.domain_fromAList, ← Aux.M12PartA.keys_domain names]
  funext k
  apply propext
  simp [HOL.LIST_TO_SET, HOL.IMAGE, List.map_map, eq_comm, and_comm]
/- HOL4: ∀names sloc tloc x f. INJ f (domain names) UNIV ∧ cut_names names sloc = SOME x ∧ strong_locals_rel f (domain names) sloc tloc ⇒ ∃y. cut_names (apply_nummap_key f names) tloc = SOME y ∧ domain y = IMAGE f (domain x) ∧ strong_locals_rel f (domain names) x y ∧ INJ f (domain x) UNIV ∧ domain x = domain names -/
theorem cut_names_lemma {α β : Type} (names : HOL.num_map β) (sloc tloc : HOL.num_map α) (x : HOL.num_map α) (f : Nat → Nat) : HOL.INJ f (sptree.domain names) HOL.UNIV ∧ cut_names names sloc = some x ∧ strong_locals_rel f (sptree.domain names) sloc tloc → ∃ y, cut_names (apply_nummap_key f names) tloc = some y ∧ sptree.domain y = HOL.IMAGE f (sptree.domain x) ∧ strong_locals_rel f (sptree.domain names) x y ∧ HOL.INJ f (sptree.domain x) HOL.UNIV ∧ sptree.domain x = sptree.domain names := by
  rintro ⟨hi, he, hr⟩
  unfold cut_names at he
  split at he
  next hs =>
    cases he
    have hd : sptree.domain (sptree.inter sloc names) = sptree.domain names := by
      rw [Aux.M12PartA.domain_inter]
      funext n
      exact propext ⟨fun h => h.2, fun h => ⟨hs n h, h⟩⟩
    have ht : HOL.SUBSET (sptree.domain (apply_nummap_key f names)) (sptree.domain tloc) := by
      rw [apply_nummap_key_domain]
      rintro n ⟨v, rfl, hv⟩
      obtain ⟨w, hw⟩ := (Aux.domain_iff _ _).mp (hs v hv)
      exact (Aux.domain_iff _ _).mpr ⟨w, hr v w hv hw⟩
    refine ⟨sptree.inter tloc (apply_nummap_key f names), by simp [cut_names, ht], ?_, ?_, by simpa [hd], hd⟩
    · rw [Aux.M12PartA.domain_inter, hd, apply_nummap_key_domain]
      funext n
      exact propext ⟨fun h => h.2, fun h => ⟨ht n (by simpa only [apply_nummap_key_domain] using h), h⟩⟩
    · intro n v hn hv
      obtain ⟨nv, hnv⟩ := (Aux.domain_iff _ _).mp hn
      have hm : sptree.domain (apply_nummap_key f names) (f n) := by
        rw [apply_nummap_key_domain]
        exact ⟨n, rfl, hn⟩
      obtain ⟨mv, hmv⟩ := (Aux.domain_iff _ _).mp hm
      rw [Aux.lookup_inter, hmv]
      apply hr n v hn
      simpa [Aux.lookup_inter, hnv] using hv
  next => cases he
/- HOL4: INJ f (domain n1) UNIV ∧ INJ f (domain n2) UNIV ∧ cut_envs (n1,n2) sloc = SOME (x1,x2) ∧ strong_locals_rel f (domain n1) sloc tloc ∧ strong_locals_rel f (domain n2) sloc tloc ⇒ ∃y1 y2. cut_envs (apply_nummaps_key f (n1,n2)) tloc = SOME (y1,y2) ∧ domain y1 = IMAGE f (domain n1) ∧ domain y2 = IMAGE f (domain n2) ∧ strong_locals_rel f (domain n1) x1 y1 ∧ strong_locals_rel f (domain n2) x2 y2 ∧ INJ f (domain x1) UNIV ∧ INJ f (domain x2) UNIV ∧ domain x1 = domain n1 ∧ domain x2 = domain n2 -/
theorem cut_envs_lemma {α : Type} (n1 n2 : HOL.num_map Unit) (sloc tloc : HOL.num_map α) (x1 x2 : HOL.num_map α) (f : Nat → Nat) : HOL.INJ f (sptree.domain n1) HOL.UNIV ∧ HOL.INJ f (sptree.domain n2) HOL.UNIV ∧ cut_envs (n1,n2) sloc = some (x1,x2) ∧ strong_locals_rel f (sptree.domain n1) sloc tloc ∧ strong_locals_rel f (sptree.domain n2) sloc tloc → ∃ y1 y2, cut_envs (apply_nummaps_key f (n1,n2)) tloc = some (y1,y2) ∧ sptree.domain y1 = HOL.IMAGE f (sptree.domain n1) ∧ sptree.domain y2 = HOL.IMAGE f (sptree.domain n2) ∧ strong_locals_rel f (sptree.domain n1) x1 y1 ∧ strong_locals_rel f (sptree.domain n2) x2 y2 ∧ HOL.INJ f (sptree.domain x1) HOL.UNIV ∧ HOL.INJ f (sptree.domain x2) HOL.UNIV ∧ sptree.domain x1 = sptree.domain n1 ∧ sptree.domain x2 = sptree.domain n2 := by
  rintro ⟨hi1,hi2,hcut,hr1,hr2⟩
  cases h1 : cut_names n1 sloc with
  | none => simp [cut_envs,h1] at hcut
  | some a =>
      cases h2 : cut_names n2 sloc with
      | none => simp [cut_envs,h1,h2] at hcut
      | some b =>
          have he : (a,b) = (x1,x2) := Option.some.inj (by simpa only [cut_envs,h1,h2] using hcut)
          cases he
          obtain ⟨y1,hy1,hd1,hr1,hi1,he1⟩ := cut_names_lemma n1 sloc tloc x1 f ⟨hi1,h1,hr1⟩
          obtain ⟨y2,hy2,hd2,hr2,hi2,he2⟩ := cut_names_lemma n2 sloc tloc x2 f ⟨hi2,h2,hr2⟩
          exact ⟨y1,y2,by simp [cut_envs,apply_nummaps_key,hy1,hy2],by simpa [he1] using hd1,by simpa [he2] using hd2,hr1,hr2,hi1,hi2,he1,he2⟩
/- HOL4: INJ f (domain (FST names) ∪ domain (SND names)) UNIV ∧ cut_env names sloc = SOME x ∧ strong_locals_rel f (domain (FST names) ∪ domain (SND names)) sloc tloc ⇒ ∃y. cut_env (apply_nummaps_key f names) tloc = SOME y ∧ domain y = IMAGE f (domain x) ∧ strong_locals_rel f (domain (FST names) ∪ domain (SND names)) x y ∧ INJ f (domain x) UNIV ∧ domain x = domain (FST names) ∪ domain (SND names) -/
theorem cut_env_lemma {α : Type} (names : HOL.num_map Unit × HOL.num_map Unit) (sloc tloc : HOL.num_map α) (x : HOL.num_map α) (f : Nat → Nat) : HOL.INJ f (HOL.UNION (sptree.domain names.1) (sptree.domain names.2)) HOL.UNIV ∧ cut_env names sloc = some x ∧ strong_locals_rel f (HOL.UNION (sptree.domain names.1) (sptree.domain names.2)) sloc tloc → ∃ y, cut_env (apply_nummaps_key f names) tloc = some y ∧ sptree.domain y = HOL.IMAGE f (sptree.domain x) ∧ strong_locals_rel f (HOL.UNION (sptree.domain names.1) (sptree.domain names.2)) x y ∧ HOL.INJ f (sptree.domain x) HOL.UNIV ∧ sptree.domain x = HOL.UNION (sptree.domain names.1) (sptree.domain names.2) := by
  rintro ⟨hi,hcut,hr⟩
  obtain ⟨hi1,hi2⟩ := INJ_UNION f _ _ hi
  have hr1 : strong_locals_rel f (sptree.domain names.1) sloc tloc := fun n v hn hv => hr n v (Or.inl hn) hv
  have hr2 : strong_locals_rel f (sptree.domain names.2) sloc tloc := fun n v hn hv => hr n v (Or.inr hn) hv
  cases hc : cut_envs names sloc with
  | none => simp [cut_env,hc] at hcut
  | some p =>
      obtain ⟨x1,x2⟩ := p
      have he : sptree.union x2 x1 = x := by simpa [cut_env,hc] using hcut
      subst x
      obtain ⟨y1,y2,hy,hy1,hy2,hr1,hr2,_,_,hx1,hx2⟩ :=
        cut_envs_lemma names.1 names.2 sloc tloc x1 x2 f ⟨hi1,hi2,hc,hr1,hr2⟩
      have hd : sptree.domain (sptree.union x2 x1) = HOL.UNION (sptree.domain names.1) (sptree.domain names.2) := by
        rw [Aux.M12PartA.domain_union,hx1,hx2]
        funext n; exact propext Or.comm
      refine ⟨sptree.union y2 y1,by simp [cut_env,hy],?_,?_,by simpa only [hd] using hi,hd⟩
      · rw [Aux.M12PartA.domain_union,hy1,hy2,hd]
        funext n
        apply propext
        constructor
        · rintro (⟨a,ha,hm⟩ | ⟨a,ha,hm⟩)
          · exact ⟨a,ha,Or.inr hm⟩
          · exact ⟨a,ha,Or.inl hm⟩
        · rintro ⟨a,ha,hm | hm⟩
          · exact Or.inr ⟨a,ha,hm⟩
          · exact Or.inl ⟨a,ha,hm⟩
      · intro n v hn hv
        rw [Aux.lookup_union] at hv ⊢
        cases hs2 : sptree.lookup n x2 with
        | some w =>
            have hv' : w = v := Option.some.inj (by simpa only [hs2] using hv)
            have hn2 : sptree.domain names.2 n := hx2 ▸ (Aux.domain_iff _ _).mpr ⟨w,hs2⟩
            have ht := hr2 n w hn2 hs2
            simpa [ht,hv']
        | none =>
            have hs1 : sptree.lookup n x1 = some v := by simpa only [hs2] using hv
            have hn1 : sptree.domain names.1 n := hx1 ▸ (Aux.domain_iff _ _).mpr ⟨v,hs1⟩
            have ht : sptree.lookup (f n) y2 = none := by
              cases ht2 : sptree.lookup (f n) y2 with
              | none => rfl
              | some w =>
                  have hm : HOL.IMAGE f (sptree.domain names.2) (f n) := hy2 ▸ (Aux.domain_iff _ _).mpr ⟨w,ht2⟩
                  obtain ⟨m,hm,hm2⟩ := hm
                  have hmn : n = m := hi.2 n m hn (Or.inr hm2) hm
                  subst m
                  obtain ⟨u,hu⟩ := (Aux.domain_iff _ _).mp (hx2.symm ▸ hm2)
                  simp [hs2] at hu
            rw [ht]
            exact hr1 n v hn1 hs1
/- HOL4: FST (apply_nummaps_key f a) = apply_nummap_key f (FST a) /\ SND (apply_nummaps_key f a) = apply_nummap_key f (SND a) -/
theorem nummaps_to_nummap {α β : Type} : Prod.fst (apply_nummaps_key f a) = apply_nummap_key f (Prod.fst a) ∧ Prod.snd (apply_nummaps_key f a) = apply_nummap_key f (Prod.snd a) := by
  simp [apply_nummaps_key]
/- HOL4: INJ f (A ∪ B) C ⇒ INJ f A C ∧ INJ f B C -/
theorem INJ_union {α β : Type} (f : α → β) (A B : HOL.set α) (C : HOL.set β) : HOL.INJ f (HOL.UNION A B) C → HOL.INJ f A C ∧ HOL.INJ f B C := by
  intro h
  rcases h with ⟨hmem, hinj⟩
  constructor
  · exact ⟨fun x hx => hmem x (Or.inl hx), fun x y hx hy he => hinj x y (Or.inl hx) (Or.inl hy) he⟩
  · exact ⟨fun x hx => hmem x (Or.inr hx), fun x y hx hy he => hinj x y (Or.inr hx) (Or.inr hy) he⟩
/- HOL4: LENGTH (list_rearrange mover xs) = LENGTH xs -/
theorem LENGTH_list_rerrange {α : Type} [Nonempty α] : ∀ (mover : Nat → Nat) (xs : List α), (list_rearrange mover xs).length = xs.length := by
  intro mover xs
  unfold list_rearrange
  split <;> simp [Aux.length_GENLIST]
/- HOL4: PERM xs ys ⇒ ∃perm. list_rearrange perm xs = ys -/
theorem list_rearrange_perm {α : Type} [Nonempty α] (xs ys : List α) : HOL.PERM xs ys → ∃ perm : Nat → Nat, list_rearrange perm xs = ys := by
  intro hp
  have h := (Aux.PERM_iff _ _).mp hp
  obtain ⟨f,hf,he⟩ := Aux.M12PartA.perm_indices h
  refine ⟨f,?_⟩
  rw [list_rearrange,if_pos hf]
  calc
    HOL.GENLIST (fun i => HOL.EL (f i) xs) xs.length =
        HOL.GENLIST (fun i => HOL.EL i ys) xs.length := by
      simp only [Aux.GENLIST_eq]
      apply List.map_congr_left
      intro i hi
      exact (he i (h.length_eq ▸ List.mem_range.mp hi)).symm
    _ = ys := by rw [h.length_eq]; exact Aux.M12PartA.genlist_el ys
/- HOL4: ∀k. (∀i. i < LENGTH l ⇒ m i < LENGTH l) ∧ k ≤ LENGTH l ⇒ GENLIST (λi. EL (m i) (MAP f l)) k = MAP f (GENLIST (λi. EL (m i) l) k) -/
theorem GENLIST_MAP {α β : Type} [Nonempty α] [Nonempty β] : ∀ (l : List α) (f : α → β) (m : Nat → Nat) (k : Nat), (∀ i, i < l.length → m i < l.length) ∧ k ≤ l.length → HOL.GENLIST (fun i => HOL.EL (m i) (List.map f l)) k = List.map f (HOL.GENLIST (fun i => HOL.EL (m i) l) k) := by
  rintro l f m k ⟨hm, hk⟩
  simp only [Aux.GENLIST_eq, List.map_map]
  apply List.map_congr_left
  intro i hi
  exact Aux.M12PartA.el_map l f (m i) (hm i (Nat.lt_of_lt_of_le (List.mem_range.mp hi) hk))
/- HOL4: ∀l f m. list_rearrange m (MAP f l) = MAP f (list_rearrange m l) -/
theorem list_rearrange_MAP {α β : Type} [Nonempty α] [Nonempty β] (l : List α) (f : α → β) (m : Nat → Nat) : list_rearrange m (List.map f l) = List.map f (list_rearrange m l) := by
  unfold list_rearrange
  simp only [List.length_map]
  split
  next h => exact GENLIST_MAP l f m l.length ⟨h.1.1, Nat.le_refl _⟩
  next => rfl
/- HOL4: ∀y x f perm tperm. domain y = IMAGE f (domain x) ∧ INJ f (domain x) UNIV ∧ strong_locals_rel f (domain x) x y ⇒ let (l,permute) = env_to_list y perm in ∃perm'. let(l',permute') = env_to_list x perm' in permute' = tperm ∧ MAP (λx,y.f x,y) l' = l -/
theorem env_to_list_perm {α : Type} (y x : HOL.num_map (word_loc α)) (f : Nat → Nat) (perm tperm : Nat → Nat → Nat) : sptree.domain y = HOL.IMAGE f (sptree.domain x) ∧ HOL.INJ f (sptree.domain x) HOL.UNIV ∧ strong_locals_rel f (sptree.domain x) x y → let q := env_to_list y perm; ∃ perm', let q' := env_to_list x perm'; q'.2 = tperm ∧ List.map (fun p => (f p.1,p.2)) q'.1 = q.1 := by
  rintro ⟨hd,hi,hr⟩
  let lx := mllist.sort key_val_compare (sptree.toAList x)
  let ly := (env_to_list y perm).1
  let g : Nat × word_loc α → Nat × word_loc α := fun p => (f p.1,p.2)
  have hp : lx.Perm (sptree.toAList x) := Aux.sort_perm _ _
  have hq : ly.Perm (sptree.toAList y) :=
    (Aux.M12PartA.rearrange_perm (perm 0) _).trans (Aux.sort_perm _ _)
  have hdx : (lx.map Prod.fst).Nodup :=
    (hp.map Prod.fst).nodup_iff.mpr (Aux.M12PartA.keys_nodup x)
  have hdg : ((lx.map g).map Prod.fst).Nodup := by
    have ht := Aux.M12PartA.map_nodup (lx.map Prod.fst) f hdx (by
      intro a ha b hb he
      have da : sptree.domain x a := by
        rw [← Aux.M12PartA.keys_domain x]
        exact (hp.map Prod.fst).mem_iff.mp ha
      have db : sptree.domain x b := by
        rw [← Aux.M12PartA.keys_domain x]
        exact (hp.map Prod.fst).mem_iff.mp hb
      exact hi.2 a b da db he)
    simpa only [g,List.map_map] using ht
  have hdy : ly.Nodup := hq.nodup_iff.mpr
    (Aux.M12PartA.nodup_of_map Prod.fst _ (Aux.M12PartA.keys_nodup y))
  have hperm : (lx.map g).Perm ly := by
    apply (List.perm_ext_iff_of_nodup (Aux.M12PartA.nodup_of_map _ _ hdg) hdy).mpr
    rintro ⟨k,v⟩
    constructor
    · intro hm
      obtain ⟨⟨a,w⟩,ha,he⟩ := List.mem_map.mp hm
      cases he
      have hx := Aux.M12PartA.mem_alist_lookup x a w (hp.mem_iff.mp ha)
      have dy := hr a w ((Aux.domain_iff _ _).mpr ⟨w,hx⟩) hx
      exact hq.mem_iff.mpr (Aux.M12PartA.lookup_mem_alist y _ _ dy)
    · intro hm
      have hy := Aux.M12PartA.mem_alist_lookup y k v (hq.mem_iff.mp hm)
      have dk : sptree.domain y k := (Aux.domain_iff _ _).mpr ⟨v,hy⟩
      rw [hd] at dk
      obtain ⟨a,hak,ha⟩ := dk
      obtain ⟨w,hw⟩ := (Aux.domain_iff _ _).mp ha
      have hh := hr a w ha hw
      rw [← hak,hy] at hh
      have hv : w = v := (Option.some.inj hh).symm
      subst w
      exact List.mem_map.mpr ⟨(a,v),hp.mem_iff.mpr
        (Aux.M12PartA.lookup_mem_alist x a v hw),by simp only [g,hak]⟩
  obtain ⟨m,hm⟩ := list_rearrange_perm (lx.map g) ly ((Aux.PERM_iff _ _).mpr hperm)
  refine ⟨(fun n => match n with | 0 => m | n+1 => tperm n),rfl,?_⟩
  exact (list_rearrange_MAP lx g m).symm.trans hm
/- HOL4: ∀tperm. st.handler = cst.handler ∧ st.stack = cst.stack ∧ st.locals_size = cst.locals_size ∧ domain y = IMAGE f (domain x) ∧ INJ f (domain x) UNIV ∧ domain y' = IMAGE f (domain x') ∧ INJ f (domain x') UNIV ∧ strong_locals_rel f (domain x) x y ∧ (case b of NONE => b' = NONE | SOME(w,h,l1,l2) => case b' of NONE => F | SOME(a,b,c,d) => c = l1 ∧ d = l2) ⇒ ∃perm. (let (l,permute) = env_to_list y cst.permute; let(l',permute') = env_to_list x perm in permute' = tperm ∧ MAP (λ(x,y). (f x,y)) l' = l ∧ ∀x y. MEM x (MAP FST l') ∧ MEM y (MAP FST l') ∧ f x = f y ⇒ x = y) ∧ s_val_eq (push_env (x',x) b (st with permute := perm)).stack (push_env (y',y) b' cst).stack -/
theorem push_env_s_val_eq {α C F C' F' : Type} (st : wordSem.state α C F) (cst : wordSem.state α C' F') (x y x' y' : HOL.num_map (word_loc α)) (f : Nat → Nat) (b b' : Option (Nat × wordLang.prog × Nat × Nat)) (tperm : Nat → Nat → Nat) : st.handler = cst.handler ∧ st.stack = cst.stack ∧ st.locals_size = cst.locals_size ∧ sptree.domain y = HOL.IMAGE f (sptree.domain x) ∧ HOL.INJ f (sptree.domain x) HOL.UNIV ∧ sptree.domain y' = HOL.IMAGE f (sptree.domain x') ∧ HOL.INJ f (sptree.domain x') HOL.UNIV ∧ strong_locals_rel f (sptree.domain x) x y ∧ (match b with | none => b' = none | some (_,_,l1,l2) => match b' with | none => False | some (_,_,c,d) => c = l1 ∧ d = l2) → ∃ perm, (let q := env_to_list y cst.permute; let q' := env_to_list x perm; q'.2 = tperm ∧ List.map (fun p => (f p.1,p.2)) q'.1 = q.1 ∧ ∀ a b, List.Mem a (List.map Prod.fst q'.1) ∧ List.Mem b (List.map Prod.fst q'.1) ∧ f a = f b → a = b) ∧ s_val_eq (push_env (x',x) b {st with permute := perm}).stack (push_env (y',y) b' cst).stack := by
  rintro ⟨hh,hs,hsize,hd,hi,_,_,hr,hb⟩
  obtain ⟨perm,hp,hm⟩ := env_to_list_perm y x f cst.permute tperm ⟨hd,hi,hr⟩
  have hkeys : HOL.LIST_TO_SET ((env_to_list x perm).1.map Prod.fst) = sptree.domain x := by
    rw [← Aux.M12PartA.keys_domain x]
    funext k
    apply propext
    exact (((Aux.M12PartA.rearrange_perm (perm 0) _).trans
      (Aux.sort_perm key_val_compare (sptree.toAList x))).map Prod.fst).mem_iff
  have hvals : (env_to_list x perm).1.map Prod.snd = (env_to_list y cst.permute).1.map Prod.snd := by
    have ht := congrArg (List.map Prod.snd) hm
    simpa only [List.map_map,Function.comp_def] using ht
  have hstack : s_val_eq st.stack cst.stack := by
    rw [← hs]
    induction st.stack with
    | nil => trivial
    | cons a xs ih => cases a; exact ⟨⟨rfl,rfl,rfl⟩,ih⟩
  refine ⟨perm,⟨hp,hm,?_⟩,?_⟩
  · rintro a b ⟨ha,hb,he⟩
    exact hi.2 a b (hkeys ▸ ha) (hkeys ▸ hb) he
  · have hopt : b.map (fun h => (st.handler,h.2.2.1,h.2.2.2)) =
        b'.map (fun h => (cst.handler,h.2.2.1,h.2.2.2)) := by
      cases b with
      | none => simp only at hb; rw [hb]; rfl
      | some q =>
          obtain ⟨w,p,a,d⟩ := q
          cases b' with
          | none => exact False.elim hb
          | some q' =>
              obtain ⟨w',p',a',d'⟩ := q'
              simp only at hb
              simp only [Option.map_some,hh,hb.1,hb.2]
    exact ⟨⟨hvals,hsize,hopt⟩,hstack⟩
/- HOL4: gc st = SOME st' ⇒ st'.fp_regs = st.fp_regs ∧ st'.mdomain = st.mdomain ∧ st'.sh_mdomain = st.sh_mdomain ∧ st'.gc_fun = st.gc_fun ∧ st'.handler = st.handler ∧ st'.clock = st.clock ∧ st'.code = st.code ∧ st'.locals = st.locals ∧ st'.locals_size = st.locals_size ∧ st'.stack_size = st.stack_size ∧ st'.stack_max = st.stack_max ∧ st'.stack_limit = st.stack_limit ∧ (st'.be ⇔ st.be) ∧ st'.ffi = st.ffi ∧ st'.compile = st.compile ∧ st'.compile_oracle = st.compile_oracle ∧ st'.code_buffer = st.code_buffer ∧ st'.data_buffer = st.data_buffer ∧ st'.permute = st.permute ∧ st'.termdep = st.termdep -/
theorem gc_frame : gc st = some st' → st'.fp_regs = st.fp_regs ∧ st'.mdomain = st.mdomain ∧ st'.sh_mdomain = st.sh_mdomain ∧ st'.gc_fun = st.gc_fun ∧ st'.handler = st.handler ∧ st'.clock = st.clock ∧ st'.code = st.code ∧ st'.locals = st.locals ∧ st'.locals_size = st.locals_size ∧ st'.stack_size = st.stack_size ∧ st'.stack_max = st.stack_max ∧ st'.stack_limit = st.stack_limit ∧ (st'.be ↔ st.be) ∧ st'.ffi = st.ffi ∧ st'.compile = st.compile ∧ st'.compile_oracle = st.compile_oracle ∧ st'.code_buffer = st.code_buffer ∧ st'.data_buffer = st.data_buffer ∧ st'.permute = st.permute ∧ st'.termdep = st.termdep := by
  unfold gc
  split
  · simp
  · split
    · simp
    · intro he; cases he; simp
/- HOL4: pop_env s = SOME s' ∧ s_key_eq s.stack (StackFrame n lsz ls opt::keys) ∧ s_val_eq s.stack vals ⇒ ∃lsz' ls' rest. vals = StackFrame n lsz' ls' opt::rest ∧ s'.locals = union (fromAList (ZIP (MAP FST ls,MAP SND ls'))) (fromAList lsz) ∧ s_key_eq s'.stack keys ∧ s_val_eq s'.stack rest ∧ case opt of NONE => s'.handler = s.handler | SOME (v1,v2) => s'.handler = v1 -/
theorem s_key_eq_val_eq_pop_env : pop_env s = some s' ∧ s_key_eq s.stack (.StackFrame n lsz ls opt :: keys) ∧ s_val_eq s.stack vals → ∃ lsz' ls' rest, vals = .StackFrame n lsz' ls' opt :: rest ∧ s'.locals = sptree.union (sptree.fromAList (List.zip (List.map Prod.fst ls) (List.map Prod.snd ls'))) (sptree.fromAList lsz) ∧ s_key_eq s'.stack keys ∧ s_val_eq s'.stack rest ∧ match opt with | none => s'.handler = s.handler | some (v1,_,_) => s'.handler = v1 := by
  rintro ⟨hp,hk,hv⟩
  cases hs : s.stack with
  | nil => simp [pop_env,hs] at hp
  | cons frame rest =>
      cases frame with
      | StackFrame m l0 l h =>
          simp only [hs,s_key_eq,s_frame_key_eq] at hk
          rcases hk with ⟨⟨hk,rfl,rfl,rfl⟩,hkeys⟩
          cases vals with
          | nil => simp [hs,s_val_eq] at hv
          | cons frame' rest' =>
              cases frame' with
              | StackFrame m' l0' l' h' =>
                  simp only [hs,s_val_eq,s_frame_val_eq] at hv
                  rcases hv with ⟨⟨hv,rfl,rfl⟩,hvals⟩
                  have he : List.zip (ls.map Prod.fst) (l'.map Prod.snd) = l := by
                    rw [← hk,← hv]
                    exact Aux.M12PartA.zip_projections l
                  refine ⟨l0',l',rest',rfl,?_⟩
                  cases h with
                  | none =>
                      simp only [pop_env,hs,Option.some.injEq] at hp
                      cases hp
                      exact ⟨by rw [he],hkeys,hvals,rfl⟩
                  | some info =>
                      obtain ⟨v,a,b⟩ := info
                      simp only [pop_env,hs,Option.some.injEq] at hp
                      cases hp
                      exact ⟨by rw [he],hkeys,hvals,rfl⟩
/- HOL4: ∀ls vals f. (∀x y. MEM x ls ∧ MEM y ls ∧ f x = f y ⇒ x = y) ∧ LENGTH ls = LENGTH vals ∧ ALOOKUP (ZIP (ls,vals)) n = SOME v ⇒ ALOOKUP (ZIP (MAP f ls,vals)) (f n) = SOME v -/
theorem ALOOKUP_key_remap_2 {α β γ : Type} : ∀ (ls : List α) (vals : List γ) (f : α → β) (n : α) (v : γ), (∀ x y, List.Mem x ls ∧ List.Mem y ls ∧ f x = f y → x = y) ∧ ls.length = vals.length ∧ HOL.ALOOKUP (List.zip ls vals) n = some v → HOL.ALOOKUP (List.zip (List.map f ls) vals) (f n) = some v := by
  rintro ls vals f n v ⟨hi, hl, hv⟩
  have hmem := Aux.ALOOKUP_some_mem _ _ _ hv
  have hn := (Aux.M12PartA.raw_mem_iff n ls).mpr (Aux.M12PartA.zip_mem_left ls vals n v hmem)
  rw [Aux.M12PartA.alookup_zip_remap ls vals f n]
  · exact hv
  · intro x hx
    exact ⟨fun he => hi x n ⟨(Aux.M12PartA.raw_mem_iff _ _).mpr hx, hn, he⟩, fun he => congrArg f he⟩
/- HOL4: INJ f (n INSERT set ls) UNIV ∧ LENGTH ls = LENGTH vals ⇒ ALOOKUP (ZIP (ls,vals)) n = ALOOKUP (ZIP (MAP f ls,vals)) (f n) -/
theorem ALOOKUP_key_remap_INJ {α β : Type} : HOL.INJ f (HOL.INSERT n (HOL.LIST_TO_SET ls)) HOL.UNIV ∧ ls.length = vals.length → HOL.ALOOKUP (List.zip ls vals) n = HOL.ALOOKUP (List.zip (List.map f ls) vals) (f n) := by
  rintro ⟨hi, _⟩
  symm
  apply Aux.M12PartA.alookup_zip_remap
  intro x hx
  exact ⟨fun he => hi.2 x n (Or.inr hx) (Or.inl rfl) he, fun he => congrArg f he⟩
/- HOL4: s ⊆ s' ∧ strong_locals_rel f s' stl cstl ⇒ strong_locals_rel f s stl cstl -/
theorem strong_locals_rel_subset : HOL.SUBSET s s' ∧ strong_locals_rel f s' stl cstl → strong_locals_rel f s stl cstl := by
  rintro ⟨hs, hrel⟩ n v hn hv
  exact hrel n v (hs n hn) hv
/- HOL4: let (l,permute) = env_to_list x perm in set (MAP FST l) = domain x -/
theorem env_to_list_keys : (let q := env_to_list x perm; HOL.LIST_TO_SET (List.map Prod.fst q.1) = sptree.domain x) := by
  simp only [env_to_list]
  rw [← Aux.M12PartA.keys_domain x]
  funext k
  apply propext
  change k ∈ (list_rearrange (perm 0) (mllist.sort _ (sptree.toAList x))).map Prod.fst ↔ _
  simp only [HOL.LIST_TO_SET, List.mem_map, Aux.M12PartA.rearrange_mem,
    (Aux.sort_perm key_val_compare (sptree.toAList x)).mem_iff]
/- HOL4: list_rearrange perm ls = e ⇒ set (MAP FST e) = set (MAP FST ls) -/
theorem list_rearrange_keys {κ α : Type} [Nonempty κ] [Nonempty α] (perm : Nat → Nat) (ls e : List (κ × α)) : list_rearrange perm ls = e → HOL.LIST_TO_SET (List.map Prod.fst e) = HOL.LIST_TO_SET (List.map Prod.fst ls) := by
  rintro rfl
  funext k
  apply propext
  change k ∈ (list_rearrange perm ls).map Prod.fst ↔ k ∈ ls.map Prod.fst
  simp only [List.mem_map, Aux.M12PartA.rearrange_mem]
/- HOL4: set (MAP FST (list_rearrange perm ls)) = set (MAP FST ls) -/
theorem list_rearrange_keys_2 {κ α : Type} [Nonempty κ] [Nonempty α] (perm : Nat → Nat) (ls : List (κ × α)) : HOL.LIST_TO_SET (List.map Prod.fst (list_rearrange perm ls)) = HOL.LIST_TO_SET (List.map Prod.fst ls) := by
  exact list_rearrange_keys perm ls _ rfl
/- HOL4: set (MAP FST (list_rearrange perm (sort key_val_compare (toAList x)))) = domain x -/
theorem MAP_FST_list_rearrange_keys_SORT {α : Type} [Nonempty α] (perm : Nat → Nat) (x : HOL.num_map (word_loc α)) : HOL.LIST_TO_SET (List.map Prod.fst (list_rearrange perm (HOL.mergesort key_val_compare (sptree.toAList x)))) = sptree.domain x := by
  rw [list_rearrange_keys_2, ← Aux.M12PartA.keys_domain x]
  funext k
  apply propext
  change k ∈ (HOL.mergesort key_val_compare (sptree.toAList x)).map Prod.fst ↔ _
  simp only [HOL.LIST_TO_SET,List.mem_map,HOL.mergesort,Aux.M12PartA.mergesortN_mem,List.take_length]
/- HOL4: set (MAP FST (sort f (toAList x))) = domain x -/
theorem MAP_FST_keys_SORT {α : Type} (f : (Nat × α) → (Nat × α) → Prop) (x : HOL.num_map α) : HOL.LIST_TO_SET (List.map Prod.fst (mllist.sort f (sptree.toAList x))) = sptree.domain x := by
  rw [← Aux.M12PartA.keys_domain x]
  funext k
  apply propext
  exact ((Aux.sort_perm f (sptree.toAList x)).map Prod.fst).mem_iff
/- HOL4: s_val_eq r'.stack st' ∧ s_key_eq y'.stack y''.stack ∧ pop_env (r' with stack := st') = SOME y'' ∧ pop_env r' = SOME y' ⇒ word_state_eq_rel y' y'' -/
theorem _root_.Aux.M12PartA.stack_ext {α : Type} (xs ys : List (stack_frame α))
    (hk : s_key_eq xs ys) (hv : s_val_eq xs ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [s_key_eq]
  | cons x xs ih =>
      cases ys with
      | nil => simp [s_key_eq] at hk
      | cons y ys =>
          cases x with
          | StackFrame m l0 l h =>
              cases y with
              | StackFrame m' l0' l' h' =>
                  simp only [s_key_eq,s_frame_key_eq] at hk
                  simp only [s_val_eq,s_frame_val_eq] at hv
                  have hl := Aux.M12PartA.pairs_ext l l' hk.1.1 hv.1.1
                  have ht := ih ys hk.2 hv.2
                  rcases hk with ⟨⟨_,rfl,rfl,rfl⟩,_⟩
                  rw [hl,ht]

theorem pop_env_frame : s_val_eq r'.stack st' ∧ s_key_eq y'.stack y''.stack ∧ pop_env {r' with stack := st'} = some y'' ∧ pop_env r' = some y' → word_state_eq_rel y' y'' := by
  rintro ⟨hv,hk,hp,hq⟩
  cases hs : r'.stack with
  | nil => simp [pop_env,hs] at hq
  | cons frame rest =>
      cases frame with
      | StackFrame m l0 l h =>
          cases st' with
          | nil => simp [hs,s_val_eq] at hv
          | cons frame' rest' =>
              cases frame' with
              | StackFrame m' l0' l' h' =>
                  simp only [hs,s_val_eq,s_frame_val_eq] at hv
                  rcases hv with ⟨⟨_,rfl,rfl⟩,hvals⟩
                  cases h with
                  | none =>
                      simp only [pop_env,hs,Option.some.injEq] at hq
                      simp only [pop_env,Option.some.injEq] at hp
                      cases hq
                      cases hp
                      have ht := Aux.M12PartA.stack_ext rest rest' hk hvals
                      simp [word_state_eq_rel,ht]
                  | some info =>
                      obtain ⟨v,a,b⟩ := info
                      simp only [pop_env,hs,Option.some.injEq] at hq
                      simp only [pop_env,Option.some.injEq] at hp
                      cases hq
                      cases hp
                      have ht := Aux.M12PartA.stack_ext rest rest' hk hvals
                      simp [word_state_eq_rel,ht]
/- HOL4: MAP (λ(x,y). (f x,y)) l' = l ⇒ MAP f (MAP FST l') = MAP FST l -/
theorem key_map_implies {α β γ : Type} (f : α → β) (l : List (β × γ)) (l' : List (α × γ)) : List.map (fun (x,y) => (f x,y)) l' = l → List.map f (List.map Prod.fst l') = List.map Prod.fst l := by
  intro h
  have hh := congrArg (List.map Prod.fst) h
  simpa [List.map_map, Function.comp_def] using hh
/- HOL4: ∀st w cst f res. word_exp st w = SOME res ∧ word_state_eq_rel st cst ∧ strong_locals_rel f (domain (get_live_exp w)) st.locals cst.locals ⇒ word_exp cst (apply_colour_exp f w) = SOME res -/
theorem apply_colour_exp_lemma {α C F : Type} : ∀ (st : wordSem.state α C F) (cst : wordSem.state α C F) (w : wordLang.exp) (f : Nat → Nat) (res : word_loc α), word_exp st w = some res ∧ word_state_eq_rel st cst ∧ strong_locals_rel f (sptree.domain (get_live_exp w)) st.locals cst.locals → word_exp cst (apply_colour_exp f w) = some res := by
  intro st cst w f
  induction w using wordLang.exp.rec
    (motive_2 := fun es => ∀ ws, word_state_eq_rel st cst →
      strong_locals_rel f (sptree.domain (big_union (es.map get_live_exp))) st.locals cst.locals →
      the_words (es.map (word_exp st)) = some ws →
      the_words ((es.map (apply_colour_exp f)).map (word_exp cst)) = some ws) with
  | Const i => intro res h; simpa only [word_exp,apply_colour_exp] using h.1
  | Var n =>
      rintro res ⟨he,hs,hr⟩
      simpa only [apply_colour_exp,word_exp,get_var] using
        hr n res (by simp [get_live_exp,Aux.M12PartA.domain_insert,HOL.INSERT])
          (by simpa only [word_exp,get_var] using he)
  | Lookup n =>
      rintro res ⟨he,hs,hr⟩
      have ht : cst.store = st.store := hs.2.1
      simpa only [apply_colour_exp,word_exp,get_store,ht] using he
  | Load e ih =>
      rintro res ⟨he,hs,hr⟩
      cases hv : word_exp st e with
      | none => simp [word_exp,hv] at he
      | some v =>
          cases v with
          | Loc a b => simp [word_exp,hv] at he
          | Word v =>
              have hv' := ih (.Word v) ⟨hv,hs,by simpa only [get_live_exp] using hr⟩
              have hm : cst.memory = st.memory := by grind only [word_state_eq_rel]
              have hd : cst.mdomain = st.mdomain := by grind only [word_state_eq_rel]
              simpa only [apply_colour_exp,word_exp,hv',mem_load,hm,hd] using
                (show mem_load v st = some res from by simpa only [word_exp,hv] using he)
  | Op op es ih =>
      rintro res ⟨he,hs,hr⟩
      cases hv : the_words (es.map (word_exp st)) with
      | none => simp [word_exp,hv] at he
      | some ws =>
          have hv' := ih ws hs (by simpa only [get_live_exp] using hr) hv
          simpa only [apply_colour_exp,word_exp,hv'] using
            (show (word_op op ws).map Word = some res from by simpa only [word_exp,hv] using he)
  | Shift sh a b iha ihb =>
      rintro res ⟨he,hs,hr⟩
      have hrs := ((strong_locals_rel_UNION (α := α)).mp
        (show strong_locals_rel f (HOL.UNION (sptree.domain (get_live_exp a))
          (sptree.domain (get_live_exp b))) st.locals cst.locals from by
            simpa only [get_live_exp,Aux.M12PartA.domain_union] using hr))
      cases ha : word_exp st a with
      | none => simp [word_exp,ha] at he
      | some va =>
          cases va with
          | Loc x y => simp [word_exp,ha] at he
          | Word va =>
              cases hb : word_exp st b with
              | none => simp [word_exp,ha,hb] at he
              | some vb =>
                  cases vb with
                  | Loc x y => simp [word_exp,ha,hb] at he
                  | Word vb =>
                      have ha' := iha (.Word va) ⟨ha,hs,hrs.1⟩
                      have hb' := ihb (.Word vb) ⟨hb,hs,hrs.2⟩
                      simpa only [apply_colour_exp,word_exp,ha',hb'] using
                        (show (word_sh sh va (HOL.w2n vb)).map Word = some res from by
                          simpa only [word_exp,ha,hb] using he)
  | nil ws hs hr he => exact he
  | cons e es ihe ihes ws hs hr he =>
      have hrs := (strong_locals_rel_UNION (α := α)).mp
        (show strong_locals_rel f (HOL.UNION (sptree.domain (get_live_exp e))
          (sptree.domain (big_union (es.map get_live_exp)))) st.locals cst.locals from by
            simpa only [List.map_cons,big_union,HOL.FOLDR,List.foldr_cons,Aux.M12PartA.domain_union] using hr)
      cases ha : word_exp st e with
      | none => simp [the_words,ha] at he
      | some v =>
          cases v with
          | Loc a b => simp [the_words,ha] at he
          | Word v =>
              cases ht : the_words (es.map (word_exp st)) with
              | none => simp [the_words,ha,ht] at he
              | some vs =>
                  have ha' := ihe (.Word v) ⟨ha,hs,hrs.1⟩
                  have ht' := ihes vs hs hrs.2 ht
                  simpa only [List.map_cons,the_words,ha',ht'] using
                    (show some (v :: vs) = some ws from by
                      simpa only [List.map_cons,the_words,ha,ht] using he)
/- HOL4: INJ f (n INSERT l) UNIV ∧ strong_locals_rel f (l DELETE n) st cst ⇒ strong_locals_rel f l (insert n v st) (insert (f n) v cst) -/
theorem strong_locals_rel_insert : HOL.INJ f (HOL.INSERT n l) HOL.UNIV ∧ strong_locals_rel f (HOL.DELETE l n) st cst → strong_locals_rel f l (sptree.insert n v st) (sptree.insert (f n) v cst) := by
  rintro ⟨hi, hr⟩ m w hm hw
  by_cases h : m = n
  · subst m
    simpa [Aux.lookup_insert] using hw
  · have hf : f m ≠ f n := fun he => h (hi.2 m n (Or.inr hm) (Or.inl rfl) he)
    rw [Aux.lookup_insert, if_neg hf]
    rw [Aux.lookup_insert, if_neg h] at hw
    exact hr m w ⟨hm, h⟩ hw
/- HOL4: LASTN (LENGTH xs +1) (x::xs) = x::xs -/
theorem LASTN_LENGTH2 {α : Type} (xs : List α) (x : α) : HOL.LASTN (xs.length + 1) (x :: xs) = x :: xs := by
  unfold HOL.LASTN
  rw [List.take_of_length_le (by simp)]
  exact List.reverse_reverse _
/- HOL4: domain t ≠ {} ⇒ toAList t ≠ [] -/
theorem toAList_not_empty {α : Type} (t : HOL.num_map α) : sptree.domain t ≠ HOL.EMPTY → sptree.toAList t ≠ [] := by
  intro hd he
  have hl := congrArg List.length he
  have hz : sptree.size t = 0 := by simpa [sptree.toAList, Aux.M12PartA.foldi_length] using hl
  exact hd (Aux.M12PartA.size_zero_domain t hz)
/- HOL4: pair_CASE ((f ## g) e) h = case e of (x,y) => h (f x) (g y) -/
theorem PAIR_CASE_PAIR_MAP {α β γ δ ε : Type} (f : α → γ) (g : β → δ) (e : α × β) (h : γ → δ → ε) : HOL.pair_CASE (HOL.PAIR_MAP f g e) h = match e with | (x,y) => h (f x) (g y) := by
  cases e
  rfl
/- HOL4: (!st'. evaluate (prog,st) = (SOME Error,st') ==> P (SOME Error,st')) /\ (?perm. P ((I ## (\s . s with permute := perm)) (evaluate (prog,st)))) ==> (?perm. P (evaluate (prog,st with permute := perm))) -/
theorem permute_swap_lemma4 {α C F : Type} (prog : wordLang.prog) (st : wordSem.state α C F) (P : Option (wordSem.result α) × wordSem.state α C F → Prop) :
    (∀ st', evaluate (prog, st) = (some .Error, st') → P (some .Error, st')) ∧
    (∃ perm, P ((fun q => (q.1, {q.2 with permute := perm})) (evaluate (prog, st)))) →
    ∃ perm, P (evaluate (prog, {st with permute := perm})) := by
  rintro ⟨herr,perm,hp⟩
  letI : Nonempty C := ⟨(st.compile_oracle 0).1⟩
  letI : Nonempty F := ⟨st.ffi.ffi_state⟩
  generalize he : evaluate (prog,st) = q at *
  obtain ⟨res,rst⟩ := q
  by_cases hr : res = some .Error
  · refine ⟨st.permute,?_⟩
    simpa only [show {st with permute := st.permute} = st from rfl,he,hr] using
      herr rst (by simpa only [hr] using he)
  · have hs := wordProps.permute_swap_lemma prog st perm
    rw [he] at hs
    obtain ⟨perm',hp'⟩ := hs hr
    exact ⟨perm',hp' ▸ hp⟩
/- HOL4: LENGTH l1 = LENGTH l2 ∧ MEM (x1,x2) (ZIP (l1,l2)) ⇒ MEM x1 l1 ∧ MEM x2 l2 -/
theorem MEM_ZIP_weak {α β : Type} (l1 : List α) (l2 : List β) (x1 : α) (x2 : β) : l1.length = l2.length ∧ List.Mem (x1,x2) (List.zip l1 l2) → List.Mem x1 l1 ∧ List.Mem x2 l2 := by
  intro h
  induction l1 generalizing l2 with
  | nil => cases l2 <;> cases h.2
  | cons a l1 ih =>
      cases l2 with
      | nil => cases h.2
      | cons b l2 =>
          change l1.length + 1 = l2.length + 1 ∧ List.Mem (x1, x2) ((a, b) :: List.zip l1 l2) at h
          rcases List.mem_cons.mp h.2 with hhead | htail
          · cases hhead
            exact ⟨List.mem_cons.mpr (Or.inl rfl), List.mem_cons.mpr (Or.inl rfl)⟩
          · have hi := ih l2 ⟨by omega, htail⟩
            exact ⟨List.mem_cons.mpr (Or.inr hi.1), List.mem_cons.mpr (Or.inr hi.2)⟩
/- HOL4: LENGTH ns = LENGTH ls /\ INJ f X UNIV /\ domain s.locals SUBSET X /\ set ns SUBSET X /\ strong_locals_rel f d s.locals t.locals ==> strong_locals_rel f d (set_vars ns ls s).locals (set_vars (MAP f ns) ls t).locals -/
theorem strong_locals_rel_set_vars_dom {α C F C' F' : Type} (ns : List Nat) (ls : List (word_loc α)) (f : Nat → Nat) (X d : HOL.set Nat) (s : wordSem.state α C F) (t : wordSem.state α C' F') :
    ns.length = ls.length ∧ HOL.INJ f X HOL.UNIV ∧ HOL.SUBSET (sptree.domain s.locals) X ∧ HOL.SUBSET (HOL.LIST_TO_SET ns) X ∧ strong_locals_rel f d s.locals t.locals →
    strong_locals_rel f d (set_vars ns ls s).locals (set_vars (List.map f ns) ls t).locals := by
  induction ns generalizing ls with
  | nil => rintro ⟨_,_,_,_,hr⟩; exact hr
  | cons a ns ih =>
      rintro ⟨hlen,hi,hs,hns,hr⟩
      cases ls with
      | nil => simp at hlen
      | cons v vs =>
          have hsub : HOL.SUBSET (HOL.LIST_TO_SET ns) X := fun x hx => hns x (List.mem_cons_of_mem a hx)
          have htail := ih vs ⟨by simpa using hlen,hi,hs,hsub,hr⟩
          have hdom := Aux.M12PartA.alist_domain_subset ns vs s.locals X hs hsub
          intro m w hm hw
          change sptree.lookup m (sptree.insert a v (sptree.alist_insert ns vs s.locals)) = some w at hw
          change sptree.lookup (f m) (sptree.insert (f a) v (sptree.alist_insert (List.map f ns) vs t.locals)) = some w
          by_cases he : m = a
          · subst m
            simpa only [Aux.lookup_insert_same] using hw
          · rw [Aux.lookup_insert,if_neg he] at hw
            have hf : f m ≠ f a := fun h => he (hi.2 m a (hdom m ((Aux.domain_iff _ _).mpr ⟨w,hw⟩)) (hns a (.head _)) h)
            rw [Aux.lookup_insert,if_neg hf]
            exact htail m w hm hw
/- HOL4: s_key_eq (push_env (x',x'') o0 s).stack (StackFrame n' bb l opt::ls) /\ env_to_list x'' s.permute = (ll,res) ==> MAP FST ll = MAP FST l /\ set (MAP FST bb) = domain x' -/
theorem s_key_eq_push_env_imp_MAP_FST {α C F : Type} (x' x'' : HOL.num_map (word_loc α)) (s : wordSem.state α C F) (n' : Option Nat) (bb : List (Nat × word_loc α)) (l : List (Nat × word_loc α)) (opt : Option (Nat × wordLang.prog × Nat × Nat)) (ls : List (wordSem.stack_frame α)) (ll : List (Nat × word_loc α)) (res : Nat → Nat → Nat) :
    s_key_eq (push_env (x', x'') opt s).stack (.StackFrame n' bb l (opt.map (fun h => (s.handler, h.2.2.1, h.2.2.2))) :: ls) ∧ env_to_list x'' s.permute = (ll, res) →
    List.map Prod.fst ll = List.map Prod.fst l ∧ HOL.LIST_TO_SET (List.map Prod.fst bb) = sptree.domain x' := by
  rintro ⟨hk,he⟩
  simp only [push_env,he,s_key_eq,s_frame_key_eq] at hk
  refine ⟨hk.1.1,?_⟩
  rw [← hk.1.2.1]
  exact Aux.M12PartA.keys_domain x'
/- HOL4: INJ f X UNIV /\ domain s.locals SUBSET X /\ n IN X /\ strong_locals_rel f d s.locals t.locals ==> strong_locals_rel f d (set_var n l s).locals (set_var (f n) l t).locals -/
theorem strong_locals_rel_set_var_dom {α C F C' F' : Type} (f : Nat → Nat) (X d : HOL.set Nat) (n : Nat) (l : word_loc α) (s : wordSem.state α C F) (t : wordSem.state α C' F') :
    HOL.INJ f X HOL.UNIV ∧ HOL.SUBSET (sptree.domain s.locals) X ∧ n ∈ X ∧ strong_locals_rel f d s.locals t.locals →
    strong_locals_rel f d (set_var n l s).locals (set_var (f n) l t).locals := by
  rintro ⟨hi, hs, hn, hr⟩ m w hm hw
  by_cases he : m = n
  · subst m
    simpa [set_var, Aux.lookup_insert] using hw
  · change sptree.lookup m (sptree.insert n l s.locals) = some w at hw
    rw [Aux.lookup_insert, if_neg he] at hw
    have hmx := hs m ((Aux.mem_domain _ _).mpr ⟨w, hw⟩)
    have hf : f m ≠ f n := fun h => he (hi.2 m n hmx hn h)
    simpa [set_var, Aux.lookup_insert, hf] using hr m w hm hw
/- HOL4: domain src SUBSET s /\ strong_locals_rel f s src tgt ==> strong_locals_rel f t src tgt -/
theorem strong_locals_rel_extend_aux {α : Type} (s t : HOL.set Nat) (f : Nat → Nat) (src tgt : HOL.num_map α) :
    HOL.SUBSET (sptree.domain src) s ∧ strong_locals_rel f s src tgt → strong_locals_rel f t src tgt := by
  rintro ⟨hs, hr⟩ n v _ hv
  exact hr n v (hs n ((Aux.mem_domain _ _).mpr ⟨v, hv⟩)) hv
/- HOL4: ∀(st:('a,'c,'ffi) wordSem$state) cst f names body exit_names live lt. colouring_ok bits f (Loop names body exit_names) live lt ∧ word_state_eq_rel st cst ∧ strong_locals_rel f (domain (get_live bits (Loop names body exit_names) live lt)) st.locals cst.locals ∧ (∀(st:('a,'c,'ffi) wordSem$state) cst f live lt. colouring_ok bits f body live lt ∧ word_state_eq_rel st cst ∧ strong_locals_rel f (domain (get_live bits body live lt)) st.locals cst.locals ⇒ ∃perm'. (let (res,rst) = evaluate (body,st with permute := perm') in res = SOME Error ∨ let (res',rcst) = evaluate (apply_colour f body,cst) in res = res' ∧ word_state_eq_rel rst rcst ∧ case res of NONE => strong_locals_rel f (domain live) rst.locals rcst.locals | SOME (Break n) => (case oEL n lt of | SOME (_,exit_names) => strong_locals_rel f (domain exit_names) rst.locals rcst.locals | NONE => T) | SOME (Continue n) => (case oEL n lt of | SOME (names,_) => strong_locals_rel f (domain names) rst.locals rcst.locals | NONE => T) | SOME _ => rst.locals = rcst.locals)) ⇒ ∃perm'. (let (res,rst) = evaluate (Loop names body exit_names, st with permute := perm') in res = SOME Error ∨ let (res',rcst) = evaluate (apply_colour f (Loop names body exit_names),cst) in res = res' ∧ word_state_eq_rel rst rcst ∧ case res of NONE => strong_locals_rel f (domain live) rst.locals rcst.locals | SOME (Break n) => (case oEL n lt of | SOME (_,exit_names) => strong_locals_rel f (domain exit_names) rst.locals rcst.locals | NONE => T) | SOME (Continue n) => (case oEL n lt of | SOME (names,_) => strong_locals_rel f (domain names) rst.locals rcst.locals | NONE => T) | SOME _ => rst.locals = rcst.locals) -/
theorem evaluate_apply_colour_Loop_helper {α C F : Type} :
  ∀ (st : wordSem.state α C F) (cst : wordSem.state α C F) (f : Nat → Nat) (names : HOL.num_map Unit) (body : wordLang.prog) (exit_names : HOL.num_map Unit) (live : HOL.num_set) (lt : List (HOL.num_set × HOL.num_set)),
    colouring_ok bits f (.Loop names body exit_names) live lt ∧ word_state_eq_rel st cst ∧ strong_locals_rel f (sptree.domain (get_live bits (.Loop names body exit_names) live lt)) st.locals cst.locals →
    (∀ (st : wordSem.state α C F) (cst : wordSem.state α C F) (f : Nat → Nat) (live : HOL.num_set) (lt : List (HOL.num_set × HOL.num_set)),
      colouring_ok bits f body live lt ∧ word_state_eq_rel st cst ∧ strong_locals_rel f (sptree.domain (get_live bits body live lt)) st.locals cst.locals →
      ∃ perm', (let q := evaluate (body, {st with permute := perm'})
        let res := q.1; let rst := q.2
        res = some .Error ∨ (let q' := evaluate (apply_colour f body, cst)
          let res' := q'.1; let rcst := q'.2
          res = res' ∧ word_state_eq_rel rst rcst ∧
          match res with
          | none => strong_locals_rel f (sptree.domain live) rst.locals rcst.locals
          | some (.Break n) => match oEL n lt with
            | some (_, exit_names) => strong_locals_rel f (sptree.domain exit_names) rst.locals rcst.locals
            | none => True
          | some (.Continue n) => match oEL n lt with
            | some (names, _) => strong_locals_rel f (sptree.domain names) rst.locals rcst.locals
            | none => True
          | some _ => rst.locals = rcst.locals))) →
    ∃ perm', (let q := evaluate (.Loop names body exit_names, {st with permute := perm'})
      let res := q.1; let rst := q.2
      res = some .Error ∨ (let q' := evaluate (apply_colour f (.Loop names body exit_names), cst)
        let res' := q'.1; let rcst := q'.2
        res = res' ∧ word_state_eq_rel rst rcst ∧
        match res with
        | none => strong_locals_rel f (sptree.domain live) rst.locals rcst.locals
        | some (.Break n) => match oEL n lt with
          | some (_, exit_names) => strong_locals_rel f (sptree.domain exit_names) rst.locals rcst.locals
          | none => True
        | some (.Continue n) => match oEL n lt with
          | some (names, _) => strong_locals_rel f (sptree.domain names) rst.locals rcst.locals
          | none => True
        | some _ => rst.locals = rcst.locals)) := by
  rintro st cst f names body exit_names live lt ⟨⟨hi1,hi2,hcb⟩,hs,hr⟩ ih
  rw [Aux.M12PartA.apply_colour_Loop]
  refine Aux.M12PartA.ColourSim.Concl.of_sim hs ?_
  refine Aux.M12PartA.ColourSim.sim_Loop
    (Aux.M12PartA.ColourSim.cut_one cut_env_lemma hi1)
    (Aux.M12PartA.ColourSim.cut_one cut_env_lemma hi2) ?_ st _ _ hr
  intro st L P hrel
  exact Aux.M12PartA.ColourSim.Concl.sim (ih st {st with locals := L, permute := P} f names _
    ⟨hcb,Aux.M12PartA.ColourSim.StEq.mk' _ _ _,hrel.to⟩)
/- HOL4: ∀bits prog st cst f live lt. bits = dimindex (:'a) ∧ colouring_ok bits f prog live lt ∧ word_state_eq_rel (st:('a,'c,'ffi) wordSem$state) cst ∧ strong_locals_rel f (domain (get_live bits prog live lt)) st.locals cst.locals ⇒ ∃perm'. let (res,rst) = evaluate(prog,st with permute:=perm') in if (res = SOME Error) then T else let (res',rcst) = evaluate(apply_colour f prog,cst) in res = res' ∧ word_state_eq_rel rst rcst ∧ (case res of NONE => strong_locals_rel f (domain live) rst.locals rcst.locals | SOME (Break n) => (case oEL n lt of | SOME (_, exit_names) => strong_locals_rel f (domain exit_names) rst.locals rcst.locals | NONE => T) | SOME (Continue n) => (case oEL n lt of | SOME (names, _) => strong_locals_rel f (domain names) rst.locals rcst.locals | NONE => T) | SOME _ => rst.locals = rcst.locals ) -/
theorem evaluate_apply_colour {α C F : Type} :
  ∀ (bits : Nat) (prog : wordLang.prog) (st : wordSem.state α C F) (cst : wordSem.state α C F) (f : Nat → Nat) (live : HOL.num_set) (lt : List (HOL.num_set × HOL.num_set)),
    bits = HOL.dimindex α ∧ colouring_ok bits f prog live lt ∧ word_state_eq_rel st cst ∧ strong_locals_rel f (sptree.domain (get_live bits prog live lt)) st.locals cst.locals →
    ∃ perm', (let q := evaluate (prog, {st with permute := perm'})
      let res := q.1; let rst := q.2
      res = some .Error ∨ (let q' := evaluate (apply_colour f prog, cst)
        let res' := q'.1; let rcst := q'.2
        res = res' ∧ word_state_eq_rel rst rcst ∧
        match res with
        | none => strong_locals_rel f (sptree.domain live) rst.locals rcst.locals
        | some (.Break n) => match oEL n lt with
          | some (_, exit_names) => strong_locals_rel f (sptree.domain exit_names) rst.locals rcst.locals
          | none => True
        | some (.Continue n) => match oEL n lt with
          | some (names, _) => strong_locals_rel f (sptree.domain names) rst.locals rcst.locals
          | none => True
        | some _ => rst.locals = rcst.locals)) := by
  open Aux.M12PartA Aux.M12PartA.ColourSim in
  rintro bits prog st cst f live lt ⟨hb,hc,hs,hr⟩
  have HE : ExpLemma α C F := apply_colour_exp_lemma
  have HC : CutLemma α := cut_env_lemma
  have H1 : CutsLemma α := cut_envs_lemma
  have H2 : PermLemma α := env_to_list_perm
  have H3 : KeysLemma α := fun _ _ => env_to_list_keys
  refine Concl.of_sim hs ?_
  replace hr : Rel f (sptree.domain (get_live bits prog live lt)) st.locals cst.locals := hr
  generalize cst.locals = L at hr
  generalize cst.permute = P
  clear hs cst
  obtain ⟨n,hn⟩ : ∃ n, sizeOf prog = n := ⟨_,rfl⟩
  induction n using Nat.strongRecOn generalizing prog st live lt L P with
  | ind n ih =>
  subst hn
  cases prog with
  | Seq p q =>
      rw [apply_colour_Seq]
      obtain ⟨_,hq,hp⟩ := hc
      exact sim_Seq (ih _ (by simp; omega) p st _ lt hp L hr P rfl)
        (fun st L P hr => ih _ (by simp; omega) q st live lt hq L hr P rfl)
  | MustTerminate p =>
      rw [apply_colour_MustTerminate]
      exact sim_MustTerminate (ih _ (by simp) p
        {st with clock := MustTerminate_limit α, termdep := st.termdep - 1} live lt hc L hr P rfl)
  | If c r ri p q =>
      rw [apply_colour_If]
      obtain ⟨_,hp,hq⟩ := hc
      simp only [get_live] at hr
      cases ri with
      | Reg r2 =>
          exact sim_If (fun v hv => hr r v (by simp only [domI]; simp) hv)
            (fun v hv => hr r2 v (by simp only [domI]; simp) hv)
            (ih _ (by simp; omega) p st live lt hp L
              (hr.mono (fun k hk => by simp only [domI,domU]; simp [hk])) P rfl)
            (ih _ (by simp; omega) q st live lt hq L
              (hr.mono (fun k hk => by simp only [domI,domU]; simp [hk])) P rfl)
      | Imm i =>
          exact sim_If (fun v hv => hr r v (by simp only [domI]; simp) hv) (fun v hv => hv)
            (ih _ (by simp; omega) p st live lt hp L
              (hr.mono (fun k hk => by simp only [domI,domU]; simp [hk])) P rfl)
            (ih _ (by simp; omega) q st live lt hq L
              (hr.mono (fun k hk => by simp only [domI,domU]; simp [hk])) P rfl)
  | Loop names body exits =>
      rw [apply_colour_Loop]
      obtain ⟨hi1,hi2,hb'⟩ := hc
      exact sim_Loop (cut_one HC hi1) (cut_one HC hi2)
        (fun st L P hr => ih _ (by simp; omega) body st names _ hb' L hr.to P rfl) st L P hr
  | Call ret dest args h =>
      cases ret with
      | none => exact Step.sim (at_Call_none ⟨hc.1.2,hc.2.2,hr⟩)
      | some q =>
          obtain ⟨vs,c,rh,l1,l2⟩ := q
          cases h with
          | none =>
              obtain ⟨ha,hv,hrh,_⟩ := hc
              exact sim_Call H1 H2 H3 ha hv hr
                (fun st L P hr => ih _ (by simp; omega) rh st live lt hrh L hr.to P rfl)
                (fun v p a b he => by cases he)
          | some q =>
              obtain ⟨v,p,a,b⟩ := q
              obtain ⟨ha,hv,hrh,hh1,hh2⟩ := hc
              refine sim_Call H1 H2 H3 ha hv hr
                (fun st L P hr => ih _ (by simp; omega) rh st live lt hrh L hr.to P rfl) ?_
              intro v' p' a' b' he
              cases he
              exact ⟨hh1,fun st L P hr => ih _ (by simp; omega) p st live lt hh2 L hr.to P rfl⟩
  | Alloc n c => exact sim_Alloc H1 H2 H3 ⟨hc.1.2,hc.2.2,hr⟩
  | Skip => exact Step.sim (at_Skip ⟨hc.1.2,hc.2.2,hr⟩)
  | Move _ _ => exact Step.sim (at_Move ⟨hc.1.2,hc.2.2,hr⟩)
  | Inst _ => exact Step.sim (at_Inst HE hb ⟨hc.1.2,hc.2.2,hr⟩)
  | Assign _ _ => exact Step.sim (at_Assign HE ⟨hc.1.2,hc.2.2,hr⟩)
  | Get _ _ => exact Step.sim (at_Get ⟨hc.1.2,hc.2.2,hr⟩)
  | Set _ _ => exact Step.sim (at_Set HE ⟨hc.1.2,hc.2.2,hr⟩)
  | Store _ _ => exact Step.sim (at_Store HE ⟨hc.1.2,hc.2.2,hr⟩)
  | OpCurrHeap _ _ _ => exact Step.sim (at_OpCurrHeap HE ⟨hc.1.2,hc.2.2,hr⟩)
  | LocValue _ _ => exact Step.sim (at_LocValue ⟨hc.1.2,hc.2.2,hr⟩)
  | StoreConsts _ _ _ _ _ => exact Step.sim (at_StoreConsts ⟨hc.1.2,hc.2.2,hr⟩)
  | Raise _ => exact Step.sim (at_Raise ⟨hc.1.2,hc.2.2,hr⟩)
  | Return _ _ => exact Step.sim (at_Return ⟨hc.1.2,hc.2.2,hr⟩)
  | Break _ => exact Step.sim (at_Break ⟨hc.1.2,hc.2.2,hr⟩)
  | Continue _ => exact Step.sim (at_Continue ⟨hc.1.2,hc.2.2,hr⟩)
  | Tick => exact Step.sim (at_Tick ⟨hc.1.2,hc.2.2,hr⟩)
  | PtrEq _ _ _ _ _ => exact Step.sim (at_PtrEq ⟨hc.1.2,hc.2.2,hr⟩)
  | Install _ _ _ _ _ _ => exact Step.sim (at_Install HC ⟨hc.1.2,hc.2.2,hr⟩)
  | DataBufferWrite _ _ => exact Step.sim (at_DataBufferWrite ⟨hc.1.2,hc.2.2,hr⟩)
  | FFI _ _ _ _ _ _ => exact Step.sim (at_FFI HC ⟨hc.1.2,hc.2.2,hr⟩)
  | ShareInst _ _ _ => exact Step.sim (at_ShareInst HE ⟨hc.1.2,hc.2.2,hr⟩)
/- HOL4: ∀exp. every_var_exp (λx. x ∈ domain (get_live_exp exp)) exp -/
theorem every_var_exp_get_live_exp : ∀ exp, every_var_exp (fun x => sptree.domain (get_live_exp exp) x) exp := by
  intro exp
  induction exp using wordLang.exp.rec
    (motive_2 := fun es => ∀ e ∈ es, every_var_exp (fun x => sptree.domain (big_union (es.map get_live_exp)) x) e) with
  | Const w => simp [every_var_exp]
  | Var n => simp [every_var_exp, get_live_exp, Aux.M12PartA.domain_insert, HOL.INSERT]
  | Lookup n => simp [every_var_exp]
  | Load e ih => simpa only [every_var_exp, get_live_exp] using ih
  | Op op es ih => simpa only [every_var_exp, get_live_exp] using ih
  | Shift sh e1 e2 ih1 ih2 =>
      simp only [every_var_exp, get_live_exp]
      constructor
      · apply Aux.M12PartA.every_exp_mono e1 _ _ ih1
        intro x hx
        exact (congrFun (Aux.M12PartA.domain_union (get_live_exp e1) (get_live_exp e2)) x).mpr (Or.inl hx)
      · apply Aux.M12PartA.every_exp_mono e2 _ _ ih2
        intro x hx
        exact (congrFun (Aux.M12PartA.domain_union (get_live_exp e1) (get_live_exp e2)) x).mpr (Or.inr hx)
  | nil e he => cases he
  | cons e es ih1 ih2 x hx =>
      rcases List.mem_cons.mp hx with rfl | hx
      · apply Aux.M12PartA.every_exp_mono x _ _ ih1
        intro n hn
        change sptree.domain (sptree.union _ _) n
        rw [Aux.M12PartA.domain_union]
        exact Or.inl hn
      · apply Aux.M12PartA.every_exp_mono x _ _ (ih2 x hx)
        intro n hn
        change sptree.domain (sptree.union _ _) n
        rw [Aux.M12PartA.domain_union]
        exact Or.inr hn
/- HOL4: check_col f numset = SOME (q,r) ⇒ q = numset /\ INJ f (domain q) UNIV /\ domain r = IMAGE f (domain q) -/
theorem check_col_INJ {α : Type} (f : Nat → Nat) (numset q : HOL.num_map α) (r : HOL.num_set) : check_col f numset = some (q,r) → q = numset ∧ HOL.INJ f (sptree.domain q) HOL.UNIV ∧ sptree.domain r = HOL.IMAGE f (sptree.domain q) := by
  unfold check_col
  dsimp only
  split
  next hd =>
    intro he
    cases he
    refine ⟨rfl, ?_, ?_⟩
    · rw [← Aux.M12PartA.keys_domain]
      apply INJ_ALL_DISTINCT_MAP
      simpa [HOL.MAP, List.map_map] using hd
    · rw [Aux.M12PartA.domain_fromAList, ← Aux.M12PartA.keys_domain]
      funext k
      apply propext
      simp [HOL.MAP, List.map_map, HOL.LIST_TO_SET, HOL.IMAGE, and_comm, eq_comm]
  next => simp
/- HOL4: wf (t:num_set) ⇒ insert (a:num) () (insert c () t) = insert (c:num) () (insert a () t) -/
theorem wf_insert_swap (t : HOL.num_set) (a c : Nat) : sptree.wf t → sptree.insert a () (sptree.insert c () t) = sptree.insert c () (sptree.insert a () t) := by
  intro h
  apply Aux.M12PartA.tree_ext
    (Aux.M12PartA.wf_insert _ _ _ (Aux.M12PartA.wf_insert _ _ _ h))
    (Aux.M12PartA.wf_insert _ _ _ (Aux.M12PartA.wf_insert _ _ _ h))
  intro k
  simp only [Aux.lookup_insert]
  by_cases ha : k = a <;> by_cases hc : k = c <;> simp [ha, hc]
/- HOL4: ∀ls h live. wf live ⇒ wf (numset_list_insert ls live) ∧ numset_list_insert ls (insert h () live) = insert h () (numset_list_insert ls live) -/
theorem numset_list_insert_swap : ∀ (ls : List Nat) (h : Nat) (live : HOL.num_set), sptree.wf live → sptree.wf (numset_list_insert ls live) ∧ numset_list_insert ls (sptree.insert h () live) = sptree.insert h () (numset_list_insert ls live) := by
  intro ls
  induction ls with
  | nil => intro h live hw; exact ⟨hw, rfl⟩
  | cons a ls ih =>
      intro h live hw
      obtain ⟨hw', he⟩ := ih h live hw
      refine ⟨Aux.M12PartA.wf_insert _ a () hw', ?_⟩
      simp only [numset_list_insert, he]
      exact wf_insert_swap _ a h hw'
/- HOL4: ∀ls f live flive live' flive'. wf live /\ domain flive = IMAGE f (domain live) /\ INJ f (domain live) UNIV /\ check_partial_col f ls live flive = SOME (live',flive') ⇒ wf live' /\ live' = numset_list_insert ls live /\ INJ f (domain live') UNIV /\ domain flive' = IMAGE f (domain live') -/
theorem check_partial_col_INJ (ls : List Nat) (f : Nat → Nat) (live flive live' flive' : HOL.num_set) : sptree.wf live ∧ sptree.domain flive = HOL.IMAGE f (sptree.domain live) ∧ HOL.INJ f (sptree.domain live) HOL.UNIV ∧ check_partial_col f ls live flive = some (live',flive') → sptree.wf live' ∧ live' = numset_list_insert ls live ∧ HOL.INJ f (sptree.domain live') HOL.UNIV ∧ sptree.domain flive' = HOL.IMAGE f (sptree.domain live') := by
  induction ls generalizing live flive with
  | nil =>
      rintro ⟨hw,hd,hi,he⟩
      simp only [check_partial_col,Option.some.injEq,Prod.mk.injEq] at he
      rcases he with ⟨rfl,rfl⟩
      exact ⟨hw,rfl,hi,hd⟩
  | cons a ls ih =>
      rintro ⟨hw,hd,hi,he⟩
      cases ha : sptree.lookup a live with
      | some v =>
          cases v
          simp only [check_partial_col,ha] at he
          obtain ⟨hw',he',hi',hd'⟩ := ih live flive ⟨hw,hd,hi,he⟩
          have hsame : sptree.insert a () live = live := by
            apply Aux.M12PartA.tree_ext (Aux.M12PartA.wf_insert _ _ _ hw) hw
            intro k
            by_cases h : k = a
            · subst k; simp [Aux.lookup_insert,ha]
            · simp [Aux.lookup_insert,h]
          have hs := (numset_list_insert_swap ls a live hw).2
          rw [hsame] at hs
          exact ⟨hw',he'.trans hs,hi',hd'⟩
      | none =>
          cases hfa : sptree.lookup (f a) flive with
          | some v => simp [check_partial_col,ha,hfa] at he
          | none =>
              simp only [check_partial_col,ha,hfa] at he
              have hne : ∀ x, sptree.domain live x → f x ≠ f a := by
                intro x hx heq
                have hfdom : sptree.domain flive (f a) := by
                  rw [hd]
                  exact ⟨x,heq.symm,hx⟩
                obtain ⟨v,hv⟩ := (Aux.domain_iff _ _).mp hfdom
                simp [hfa] at hv
              have hi0 : HOL.INJ f (sptree.domain (sptree.insert a () live)) HOL.UNIV := by
                rw [Aux.M12PartA.domain_insert]
                refine ⟨fun _ _ => trivial,?_⟩
                intro x y hx hy heq
                rcases hx with rfl | hx <;> rcases hy with rfl | hy
                · rfl
                · exact False.elim (hne y hy heq.symm)
                · exact False.elim (hne x hx heq)
                · exact hi.2 x y hx hy heq
              have hd0 : sptree.domain (sptree.insert (f a) () flive) =
                  HOL.IMAGE f (sptree.domain (sptree.insert a () live)) := by
                rw [Aux.M12PartA.domain_insert,Aux.M12PartA.domain_insert,hd]
                funext k
                apply propext
                constructor
                · rintro (rfl | ⟨x,rfl,hx⟩)
                  · exact ⟨a,rfl,Or.inl rfl⟩
                  · exact ⟨x,rfl,Or.inr hx⟩
                · rintro ⟨x,rfl,(rfl | hx)⟩
                  · exact Or.inl rfl
                  · exact Or.inr ⟨x,rfl,hx⟩
              obtain ⟨hw',he',hi',hd'⟩ := ih _ _ ⟨Aux.M12PartA.wf_insert _ _ _ hw,hd0,hi0,he⟩
              exact ⟨hw',he'.trans (numset_list_insert_swap ls a live hw).2,hi',hd'⟩
/- HOL4: domain (insert num () live) = domain (union (insert num () LN) live) -/
theorem domain_insert_eq_union : ∀ (num : Nat) (live : HOL.num_set), sptree.domain (sptree.insert num () live) = sptree.domain (sptree.union (sptree.insert num () HOL.LN) live) := by
  intro num live
  rw [Aux.M12PartA.domain_union, Aux.M12PartA.domain_insert, Aux.M12PartA.domain_insert]
  funext n
  apply propext
  simp [sptree.domain, HOL.UNION, HOL.INSERT, HOL.EMPTY]
/- HOL4: domain (numset_list_insert ls live) = domain (union (numset_list_insert ls LN) live) -/
theorem domain_numset_list_insert_eq_union : ∀ (ls : List Nat) (live : HOL.num_set), sptree.domain (numset_list_insert ls live) = sptree.domain (sptree.union (numset_list_insert ls HOL.LN) live) := by
  intro ls live
  rw [Aux.M12PartA.domain_union, domain_numset_list_insert, domain_numset_list_insert]
  funext n
  apply propext
  simp [sptree.domain, HOL.UNION, HOL.EMPTY, or_comm]
/- HOL4: ∀exp. set(get_reads_exp exp) = domain (get_live_exp exp) -/
theorem get_reads_exp_get_live_exp : ∀ exp, HOL.LIST_TO_SET (get_reads_exp exp) = sptree.domain (get_live_exp exp) := by
  intro exp
  induction exp using wordLang.exp.rec
    (motive_2 := fun es => HOL.LIST_TO_SET (es.flatMap get_reads_exp) = sptree.domain (big_union (es.map get_live_exp))) with
  | Const w => funext k; apply propext; simp [get_reads_exp, get_live_exp, sptree.domain, HOL.LIST_TO_SET, HOL.EMPTY]
  | Var n =>
      funext k
      apply propext
      simp [get_reads_exp, get_live_exp, Aux.M12PartA.domain_insert, sptree.domain, HOL.LIST_TO_SET, HOL.INSERT, HOL.EMPTY]
  | Lookup n => funext k; apply propext; simp [get_reads_exp, get_live_exp, sptree.domain, HOL.LIST_TO_SET, HOL.EMPTY]
  | Load e ih => simpa only [get_reads_exp, get_live_exp] using ih
  | Op op es ih => simpa only [get_reads_exp, get_live_exp] using ih
  | Shift sh e1 e2 ih1 ih2 =>
      simp only [get_reads_exp, get_live_exp, Aux.M12PartA.domain_union]
      funext k
      apply propext
      change k ∈ get_reads_exp e1 ++ get_reads_exp e2 ↔ _
      simp only [List.mem_append]
      rw [← ih1, ← ih2]
      rfl
  | nil => funext k; apply propext; simp [big_union, HOL.FOLDR, sptree.domain, HOL.LIST_TO_SET, HOL.EMPTY]
  | cons e es ih1 ih2 =>
      change HOL.LIST_TO_SET (get_reads_exp e ++ es.flatMap get_reads_exp) = sptree.domain (sptree.union (get_live_exp e) (big_union (es.map get_live_exp)))
      rw [Aux.M12PartA.domain_union, ← ih1, ← ih2]
      funext k
      apply propext
      exact List.mem_append
/- HOL4: ∀ls n t. lookup n (numset_list_insert ls t) = if MEM n ls then SOME () else lookup n t -/
theorem lookup_numset_list_insert : ∀ (ls : List Nat) (n : Nat) (t : HOL.num_set), sptree.lookup n (numset_list_insert ls t) = if List.Mem n ls then some () else sptree.lookup n t := by
  intro ls n t
  induction ls with
  | nil =>
      have hn : ¬ List.Mem n [] := fun h => nomatch h
      simp [numset_list_insert, hn]
  | cons a ls ih =>
      simp only [numset_list_insert, Aux.lookup_insert, ih]
      have hm : List.Mem n (a :: ls) ↔ n = a ∨ List.Mem n ls := by
        constructor
        · intro h; cases h with
          | head => exact Or.inl rfl
          | tail _ ht => exact Or.inr ht
        · rintro (rfl | ht)
          · exact .head _
          · exact .tail _ ht
      rw [hm]
      by_cases hn : n = a <;> simp [hn]
/- HOL4: ∀t t' ls. wf t ∧ wf t' ∧ domain t' = set ls ⇒ numset_list_insert ls t = union t' t -/
theorem numset_list_insert_eq_UNION : ∀ (t t' : HOL.num_set) (ls : List Nat), sptree.wf t ∧ sptree.wf t' ∧ sptree.domain t' = HOL.LIST_TO_SET ls → numset_list_insert ls t = sptree.union t' t := by
  rintro t t' ls ⟨hw, hw', hd⟩
  have he : sptree.domain (numset_list_insert ls t) = sptree.domain (sptree.union t' t) := by
    rw [domain_numset_list_insert, Aux.M12PartA.domain_union, hd]
    funext n
    apply propext
    exact or_comm
  apply Aux.M12PartA.tree_ext (numset_list_insert_swap ls 0 t hw).1 (Aux.M12PartA.wf_union _ _ hw' hw)
  intro n
  have hi := Iff.of_eq (congrFun he n)
  simp only [Aux.domain_iff] at hi
  cases h1 : sptree.lookup n (numset_list_insert ls t) <;>
    cases h2 : sptree.lookup n (sptree.union t' t) <;> simp_all
/- HOL4: wf t ⇒ delete a (delete c t) = delete c (delete a t) -/
theorem wf_delete_swap {α : Type} : ∀ (t : HOL.num_map α) (a c : Nat), sptree.wf t → sptree.delete a (sptree.delete c t) = sptree.delete c (sptree.delete a t) := by
  intro t a c hw
  apply Aux.M12PartA.tree_ext
    (Aux.M12PartA.wf_delete _ _ (Aux.M12PartA.wf_delete _ _ hw))
    (Aux.M12PartA.wf_delete _ _ (Aux.M12PartA.wf_delete _ _ hw))
  intro k
  simp only [Aux.lookup_delete]
  by_cases ha : k = a <;> by_cases hc : k = c <;> simp [ha, hc]
/- HOL4: ∀ls h live. wf live ⇒ wf (numset_list_delete ls live) ∧ numset_list_delete ls (delete h live) = delete h (numset_list_delete ls live) -/
theorem numset_list_delete_swap {α : Type} : ∀ (ls : List Nat) (h : Nat) (live : HOL.num_map α), sptree.wf live → sptree.wf (numset_list_delete ls live) ∧ numset_list_delete ls (sptree.delete h live) = sptree.delete h (numset_list_delete ls live) := by
  intro ls
  induction ls with
  | nil => intro h live hw; exact ⟨hw, rfl⟩
  | cons a ls ih =>
      intro h live hw
      obtain ⟨hw', he⟩ := ih h (sptree.delete a live) (Aux.M12PartA.wf_delete _ _ hw)
      refine ⟨hw', ?_⟩
      simp only [numset_list_delete]
      rw [wf_delete_swap live a h hw]
      exact he
/- HOL4: ∀ls t live. wf t ⇒ FOLDR delete t ls = numset_list_delete ls t -/
theorem wf_numset_list_delete_eq {α β : Type} : ∀ (ls : List Nat) (t : HOL.num_map α) (live : β), sptree.wf t → HOL.FOLDR sptree.delete t ls = numset_list_delete ls t := by
  intro ls
  induction ls with
  | nil => intro t live hw; rfl
  | cons a ls ih =>
      intro t live hw
      change sptree.delete a (HOL.FOLDR sptree.delete t ls) = numset_list_delete ls (sptree.delete a t)
      rw [ih t live hw]
      exact (numset_list_delete_swap ls a t hw).2.symm
/- HOL4: ∀exp. wf(get_live_exp exp) -/
theorem wf_get_live_exp : ∀ exp, sptree.wf (get_live_exp exp) := by
  intro exp
  induction exp using wordLang.exp.rec
    (motive_2 := fun es => sptree.wf (big_union (es.map get_live_exp))) with
  | Const w => simp [get_live_exp, sptree.wf]
  | Var n => simpa only [get_live_exp] using Aux.M12PartA.wf_insert (HOL.LN : HOL.num_set) n () (by trivial)
  | Lookup n => simp [get_live_exp, sptree.wf]
  | Load e ih => simpa only [get_live_exp] using ih
  | Op op es ih => simpa only [get_live_exp] using ih
  | Shift sh e1 e2 ih1 ih2 => simpa only [get_live_exp] using Aux.M12PartA.wf_union _ _ ih1 ih2
  | nil => trivial
  | cons e es ih1 ih2 => exact Aux.M12PartA.wf_union _ _ ih1 ih2
/- HOL4: INJ f (s ∪ t) UNIV ⇒ IMAGE f (s DIFF t) = (IMAGE f s) DIFF (IMAGE f t) -/
theorem IMAGE_DIFF {α β : Type} : HOL.INJ f (HOL.UNION s t) HOL.UNIV → HOL.IMAGE f (HOL.DIFF s t) = HOL.DIFF (HOL.IMAGE f s) (HOL.IMAGE f t) := by
  exact INJ_IMP_IMAGE_DIFF f s t
/- HOL4: ∀f writes reads live flive livein flivein. wf live ∧ domain flive = IMAGE f (domain live) ∧ INJ f (domain live) UNIV ∧ check_clash_tree f (Delta writes reads) live flive = SOME (livein,flivein) ⇒ wf livein ∧ INJ f (domain livein) UNIV ∧ INJ f (domain live UNION set writes) UNIV ∧ livein = numset_list_insert reads (numset_list_delete writes live) ∧ domain flivein = IMAGE f (domain livein) -/
theorem _root_.Aux.M12PartA.delete_list_domain {α : Type} (ls : List Nat) (t : HOL.num_map α) :
    sptree.domain (numset_list_delete ls t) = HOL.DIFF (sptree.domain t) (HOL.LIST_TO_SET ls) := by
  induction ls generalizing t with
  | nil =>
      funext k
      apply propext
      simp [numset_list_delete,HOL.DIFF,HOL.LIST_TO_SET]
  | cons a ls ih =>
      rw [numset_list_delete,ih]
      funext k
      apply propext
      simp only [HOL.DIFF,HOL.LIST_TO_SET,List.mem_cons,Aux.domain_iff,Aux.lookup_delete]
      by_cases h : k = a <;> simp [h,not_or,and_comm,and_left_comm,and_assoc]

theorem check_clash_tree_delta : ∀ (f : Nat → Nat) (writes reads : List Nat) (live flive livein flivein : HOL.num_set), sptree.wf live ∧ sptree.domain flive = HOL.IMAGE f (sptree.domain live) ∧ HOL.INJ f (sptree.domain live) HOL.UNIV ∧ check_clash_tree f (.Delta writes reads) live flive = some (livein,flivein) → sptree.wf livein ∧ HOL.INJ f (sptree.domain livein) HOL.UNIV ∧ HOL.INJ f (HOL.UNION (sptree.domain live) (HOL.LIST_TO_SET writes)) HOL.UNIV ∧ livein = numset_list_insert reads (numset_list_delete writes live) ∧ sptree.domain flivein = HOL.IMAGE f (sptree.domain livein) := by
  rintro f writes reads live flive livein flivein ⟨hw,hd,hi,he⟩
  rw [check_clash_tree] at he
  cases hc : check_partial_col f writes live flive with
  | none => simp [hc] at he
  | some q =>
      obtain ⟨lw,fw⟩ := q
      have hp := check_partial_col_INJ writes f live flive lw fw ⟨hw,hd,hi,hc⟩
      have hiw : HOL.INJ f (HOL.UNION (sptree.domain live) (HOL.LIST_TO_SET writes)) HOL.UNIV := by
        simpa only [hp.2.1,domain_numset_list_insert,HOL.UNION,or_comm] using hp.2.2.1
      have hmap : HOL.LIST_TO_SET (writes.map f) = HOL.IMAGE f (HOL.LIST_TO_SET writes) := by
        funext k
        apply propext
        simp [HOL.LIST_TO_SET,HOL.IMAGE,eq_comm,and_comm]
      have hdd : sptree.domain (numset_list_delete (HOL.MAP f writes) flive) =
          HOL.IMAGE f (sptree.domain (numset_list_delete writes live)) := by
        rw [Aux.M12PartA.delete_list_domain,Aux.M12PartA.delete_list_domain,hd]
        rw [HOL.MAP,hmap,IMAGE_DIFF (α := Nat) (β := Nat) hiw]
      have hid : HOL.INJ f (sptree.domain (numset_list_delete writes live)) HOL.UNIV := by
        rw [Aux.M12PartA.delete_list_domain]
        exact ⟨fun _ _ => trivial,fun x y hx hy h => hi.2 x y hx.1 hy.1 h⟩
      have hwd := (numset_list_delete_swap writes 0 live hw).1
      have hr := check_partial_col_INJ reads f _ _ livein flivein ⟨hwd,hdd,hid,by simpa only [hc] using he⟩
      exact ⟨hr.1,hr.2.2.1,hiw,hr.2.1,hr.2.2.2⟩
/- HOL4: ∀bits i live. wf live ⇒ ∃writes reads. get_delta_inst bits i = Delta writes reads ∧ get_live_inst bits i live = numset_list_insert reads (numset_list_delete writes live) ∧ domain (get_writes_inst bits i) = set writes -/
theorem get_delta_inst_live : ∀ (bits : Nat) (i : asm.inst) (live : HOL.num_set), sptree.wf live → ∃ writes reads, get_delta_inst bits i = .Delta writes reads ∧ get_live_inst bits i live = numset_list_insert reads (numset_list_delete writes live) ∧ sptree.domain (get_writes_inst bits i) = HOL.LIST_TO_SET writes := by
  intro bits i live hw
  cases i
  case' Arith ar =>
    cases ar
    case' Binop op r1 r2 ri => cases ri
    case' Shift sh r1 r2 ri => cases ri
  case' Mem op r ad => cases op <;> cases ad
  case' FP fp => cases fp
  all_goals
    by_cases hb : bits = 64
    all_goals
      simp only [get_delta_inst,hb,ite_true,ite_false]
      refine ⟨_,_,rfl,?_,?_⟩
      · simp only [get_live_inst,numset_list_insert,numset_list_delete,hb,ite_true,ite_false]
        all_goals
          apply Aux.M12PartA.tree_ext
          · repeat first | assumption | apply Aux.M12PartA.wf_insert | apply Aux.M12PartA.wf_delete
          · repeat first | assumption | apply Aux.M12PartA.wf_insert | apply Aux.M12PartA.wf_delete
          · intro k
            simp only [Aux.lookup_insert,Aux.lookup_delete]
            grind
      · simp only [get_writes_inst,hb,ite_true,ite_false,Aux.M12PartA.domain_insert]
        funext k
        apply propext
        simp [HOL.INSERT,HOL.LIST_TO_SET,sptree.domain,HOL.EMPTY,or_comm,or_left_comm,or_assoc]
section
open Aux.M12PartA

theorem _root_.Aux.M12PartA.seq_check (f : Nat → Nat) (t1 t2 : clash_tree) (l fl li fi : num_set)
    (he : check_clash_tree f (.Seq t1 t2) l fl = some (li,fi)) :
    ∃ m fm, check_clash_tree f t2 l fl = some (m,fm) ∧
      check_clash_tree f t1 m fm = some (li,fi) := by
  cases hq : check_clash_tree f t2 l fl with
  | none => simp [check_clash_tree,hq] at he
  | some q =>
      obtain ⟨m,fm⟩ := q
      exact ⟨m,fm,rfl,by simpa only [check_clash_tree,hq] using he⟩

theorem _root_.Aux.M12PartA.set_check (f : Nat → Nat) (s l fl li fi : num_set) (hw : sptree.wf s)
    (he : check_clash_tree f (.Set s) l fl = some (li,fi)) :
    sptree.wf li ∧ INJ f (sptree.domain li) UNIV ∧ li = s ∧
      sptree.domain fi = IMAGE f (sptree.domain li) := by
  have h := check_col_INJ f s li fi he
  exact ⟨h.1 ▸ hw,h.2.1,h.1,h.2.2⟩

theorem _root_.Aux.M12PartA.difference_lookup {α β : Type} (s : num_map α) (t : num_map β) (k : Nat) :
    sptree.lookup k (sptree.difference s t) =
      if (sptree.lookup k t).isSome then none else sptree.lookup k s := by
  induction s generalizing t k <;> cases t <;> simp only [sptree.difference]
  all_goals by_cases hk : k = 0
  all_goals by_cases he : EVEN k
  all_goals simp_all [Aux.lookup_mk_BN,Aux.lookup_mk_BS,sptree.lookup]

theorem _root_.Aux.M12PartA.insert_difference_union (s t : num_set) (hs : sptree.wf s) (ht : sptree.wf t) :
    word_alloc.numset_list_insert ((sptree.toAList (sptree.difference t s)).map Prod.fst) s =
      sptree.union s t := by
  have hd : sptree.domain (word_alloc.numset_list_insert ((sptree.toAList (sptree.difference t s)).map Prod.fst) s) =
      sptree.domain (sptree.union s t) := by
    rw [domain_numset_list_insert,keys_domain,domain_union]
    funext k
    apply propext
    simp only [HOL.UNION,Aux.domain_iff,difference_lookup]
    cases h1 : sptree.lookup k s <;> cases h2 : sptree.lookup k t <;> simp [h1,h2]
  apply tree_ext (numset_list_insert_swap _ 0 s hs).1 (wf_union s t hs ht)
  intro k
  have hh := Iff.of_eq (congrFun hd k)
  simp only [Aux.domain_iff] at hh
  cases h1 : sptree.lookup k (word_alloc.numset_list_insert ((sptree.toAList (sptree.difference t s)).map Prod.fst) s) <;>
    cases h2 : sptree.lookup k (sptree.union s t) <;> simp_all

theorem _root_.Aux.M12PartA.branch_check (f : Nat → Nat) (t1 t2 : clash_tree) (l fl li fi : num_set)
    (he : check_clash_tree f (.Branch none t1 t2) l fl = some (li,fi)) :
    ∃ a fa b fb, check_clash_tree f t1 l fl = some (a,fa) ∧
      check_clash_tree f t2 l fl = some (b,fb) ∧
      check_partial_col f ((sptree.toAList (sptree.difference b a)).map Prod.fst) a fa = some (li,fi) := by
  cases h1 : check_clash_tree f t1 l fl with
  | none => simp [check_clash_tree,h1] at he
  | some a =>
      obtain ⟨a,fa⟩ := a
      cases h2 : check_clash_tree f t2 l fl with
      | none => simp [check_clash_tree,h1,h2] at he
      | some b =>
          obtain ⟨b,fb⟩ := b
          exact ⟨a,fa,b,fb,rfl,rfl,by simpa only [check_clash_tree,h1,h2,HOL.MAP] using he⟩

theorem _root_.Aux.M12PartA.branch_some_check (f : Nat → Nat) (s : num_set) (t1 t2 : clash_tree) (l fl li fi : num_set)
    (he : check_clash_tree f (.Branch (some s) t1 t2) l fl = some (li,fi)) :
    ∃ a fa b fb, check_clash_tree f t1 l fl = some (a,fa) ∧
      check_clash_tree f t2 l fl = some (b,fb) ∧ check_col f s = some (li,fi) := by
  cases h1 : check_clash_tree f t1 l fl with
  | none => simp [check_clash_tree,h1] at he
  | some a =>
      obtain ⟨a,fa⟩ := a
      cases h2 : check_clash_tree f t2 l fl with
      | none => simp [check_clash_tree,h1,h2] at he
      | some b =>
          obtain ⟨b,fb⟩ := b
          exact ⟨a,fa,b,fb,rfl,rfl,by simpa only [check_clash_tree,h1,h2] using he⟩

theorem _root_.Aux.M12PartA.union_comm (s t : num_set) (hs : sptree.wf s) (ht : sptree.wf t) :
    sptree.union s t = sptree.union t s := by
  apply tree_ext (wf_union _ _ hs ht) (wf_union _ _ ht hs)
  intro k
  simp only [Aux.lookup_union]
  cases h1 : sptree.lookup k s <;> cases h2 : sptree.lookup k t <;> simp_all

theorem _root_.Aux.M12PartA.delta_result (bits : Nat) (p : wordLang.prog) (lt : List (num_set × num_set))
    (f : Nat → Nat) (live flive li fi : num_set) (writes reads : List Nat)
    (hw : sptree.wf live) (hd : sptree.domain flive = IMAGE f (sptree.domain live))
    (hi : INJ f (sptree.domain live) UNIV)
    (he : check_clash_tree f (.Delta writes reads) live flive = some (li,fi))
    (hl : get_live bits p live lt = word_alloc.numset_list_insert reads (numset_list_delete writes live))
    (hwr : sptree.domain (get_writes bits p) = LIST_TO_SET writes)
    (hc : colouring_ok bits f p live lt ↔ INJ f (sptree.domain (get_live bits p live lt)) UNIV ∧
      INJ f (sptree.domain (sptree.union (get_writes bits p) live)) UNIV) :
    sptree.wf li ∧ INJ f (sptree.domain li) UNIV ∧ colouring_ok bits f p live lt ∧
      li = get_live bits p live lt ∧ sptree.domain fi = IMAGE f (sptree.domain li) := by
  have h := check_clash_tree_delta f writes reads live flive li fi ⟨hw,hd,hi,he⟩
  have heq : li = get_live bits p live lt := h.2.2.2.1.trans hl.symm
  refine ⟨h.1,h.2.1,hc.mpr ⟨heq ▸ h.2.1,?_⟩,heq,h.2.2.2.2⟩
  rw [domain_union,hwr]
  exact ⟨fun _ _ => trivial,fun x y hx hy heq =>
    h.2.2.1.2 x y (hx.elim Or.inr Or.inl) (hy.elim Or.inr Or.inl) heq⟩

theorem _root_.Aux.M12PartA.insert_reads (e : wordLang.exp) (live : num_set) (hw : sptree.wf live) :
    word_alloc.numset_list_insert (get_reads_exp e) live = sptree.union (get_live_exp e) live :=
  numset_list_insert_eq_UNION live (get_live_exp e) (get_reads_exp e)
    ⟨hw,wf_get_live_exp e,(get_reads_exp_get_live_exp e).symm⟩

theorem _root_.Aux.M12PartA.oel_mem {α : Type} (n : Nat) (ls : List α) (a : α) (he : oEL n ls = some a) :
    List.Mem a ls := by
  induction ls generalizing n with
  | nil => simp [oEL] at he
  | cons b ls ih =>
      cases n with
      | zero => cases he; exact .head _
      | succ n => exact .tail _ (ih n he)

theorem _root_.Aux.M12PartA.inj_writes (f : Nat → Nat) (writes : List Nat) (live : num_set)
    (h : INJ f (UNION (sptree.domain live) (LIST_TO_SET writes)) UNIV) :
    INJ f (sptree.domain (sptree.union (word_alloc.numset_list_insert writes HOL.LN) live)) UNIV := by
  rw [domain_union,domain_numset_list_insert]
  refine ⟨fun _ _ => trivial,fun x y hx hy heq => h.2 x y ?_ ?_ heq⟩
  · exact hx.elim (fun h => h.elim False.elim Or.inr) Or.inl
  · exact hy.elim (fun h => h.elim False.elim Or.inr) Or.inl

set_option maxHeartbeats 4000000 in
theorem _root_.Aux.M12PartA.clash_fuel (fuel bits : Nat) (prog : wordLang.prog) (lt : List (num_set × num_set))
    (f : Nat → Nat) (live flive li fi : num_set) (hsize : sizeOf prog ≤ fuel)
    (hc : wf_cutsets prog) (hw : sptree.wf live)
    (hlt : ∀ p, List.Mem p lt → sptree.wf p.1 ∧ sptree.wf p.2)
    (hd : sptree.domain flive = IMAGE f (sptree.domain live)) (hi : INJ f (sptree.domain live) UNIV)
    (he : check_clash_tree f (get_clash_tree_fuel fuel bits prog lt) live flive = some (li,fi)) :
    sptree.wf li ∧ INJ f (sptree.domain li) UNIV ∧ colouring_ok bits f prog live lt ∧
      li = get_live bits prog live lt ∧ sptree.domain fi = IMAGE f (sptree.domain li) := by
  induction fuel generalizing prog lt live flive li fi with
  | zero => cases prog <;> simp at hsize
  | succ fuel ih =>
      cases prog
      case' Inst i =>
        obtain ⟨writes,reads,hdelta,hl,hwr⟩ := get_delta_inst_live bits i live hw
        simp only [get_clash_tree_fuel,hdelta] at he
        exact delta_result bits (.Inst i) lt f live flive li fi writes reads hw hd hi he hl hwr Iff.rfl
      case' Move pri ls =>
        apply delta_result bits (.Move pri ls) lt f live flive li fi _ _ hw hd hi he
        · simpa only [get_live] using congrArg (word_alloc.numset_list_insert (ls.map Prod.snd))
            (wf_numset_list_delete_eq (ls.map Prod.fst) live () hw)
        · funext k; apply propext
          simp [get_writes,domain_numset_list_insert,HOL.UNION,sptree.domain,HOL.EMPTY]
        · rfl
      case' MustTerminate p =>
        exact ih p lt live flive li fi (by simp at hsize; omega) hc hw hlt hd hi he
      case' Seq p q =>
        obtain ⟨m,fm,hq,hp⟩ := seq_check f _ _ live flive li fi he
        have hq := ih q lt live flive m fm (by simp at hsize; omega) hc.2 hw hlt hd hi hq
        have hp := ih p lt m fm li fi (by simp at hsize; omega) hc.1 hq.1 hlt hq.2.2.2.2 hq.2.1 hp
        refine ⟨hp.1,hp.2.1,?_,?_,hp.2.2.2.2⟩
        · change INJ f (sptree.domain (get_live bits p (get_live bits q live lt) lt)) UNIV ∧ _
          rw [← hq.2.2.2.1]
          exact ⟨hp.2.2.2.1 ▸ hp.2.1,hq.2.2.1,hp.2.2.1⟩
        · simpa only [get_live,← hq.2.2.2.1] using hp.2.2.2.1
      case' If cmp r ri p q =>
        let reads := match ri with | .Reg r2 => [r,r2] | .Imm _ => [r]
        have he' : check_clash_tree f (.Seq (.Delta [] reads)
            (.Branch none (get_clash_tree_fuel fuel bits p lt) (get_clash_tree_fuel fuel bits q lt)))
            live flive = some (li,fi) := by cases ri <;> exact he
        obtain ⟨m,fm,hm,hdlt⟩ := seq_check f _ _ live flive li fi he'
        obtain ⟨a,fa,b,fb,hp,hq,hmerge⟩ := branch_check f _ _ live flive m fm hm
        have hp := ih p lt live flive a fa (by simp at hsize; omega) hc.1 hw hlt hd hi hp
        have hq := ih q lt live flive b fb (by simp at hsize; omega) hc.2 hw hlt hd hi hq
        have hm := check_partial_col_INJ _ f a fa m fm ⟨hp.1,hp.2.2.2.2,hp.2.1,hmerge⟩
        have hmu : m = sptree.union a b := hm.2.1.trans (insert_difference_union a b hp.1 hq.1)
        have h := check_clash_tree_delta f [] reads m fm li fi ⟨hm.1,hm.2.2.2,hm.2.2.1,hdlt⟩
        have heq : li = get_live bits (.If cmp r ri p q) live lt := by
          rw [h.2.2.2.1,hmu,hp.2.2.2.1,hq.2.2.2.1]
          cases ri <;> simp only [reads,get_live,numset_list_delete,word_alloc.numset_list_insert]
          · exact wf_insert_swap _ _ _ (wf_union _ _ (hp.2.2.2.1 ▸ hp.1) (hq.2.2.2.1 ▸ hq.1))
        refine ⟨h.1,h.2.1,⟨?_,hp.2.2.1,hq.2.2.1⟩,heq,h.2.2.2.2⟩
        simpa only [get_live] using (heq ▸ h.2.1 : INJ f (sptree.domain (get_live bits (.If cmp r ri p q) live lt)) UNIV)
      case' Loop names p exits =>
        obtain ⟨m,fm,hrest,hname⟩ := seq_check f _ _ live flive li fi he
        have hn := set_check f names m fm li fi hc.1 hname
        obtain ⟨b,fb,hbody,hexit⟩ := seq_check f _ _ live flive m fm hrest
        have hx := set_check f exits b fb m fm hc.2.1 hexit
        obtain ⟨ns,fns,hns,hp⟩ := seq_check f _ _ live flive b fb hbody
        have hns := set_check f names live flive ns fns hc.1 hns
        have hp := ih p ((names,exits)::lt) ns fns b fb (by simp at hsize; omega)
          hc.2.2 hns.1 (by
            intro a ha
            cases ha with
            | head => exact ⟨hc.1,hc.2.1⟩
            | tail _ ha => exact hlt a ha) hns.2.2.2 hns.2.1 hp
        refine ⟨hn.1,hn.2.1,?_,hn.2.2.1,hn.2.2.2⟩
        exact ⟨hn.2.2.1 ▸ hn.2.1,hx.2.2.1 ▸ hx.2.1,by simpa only [hns.2.2.1] using hp.2.2.1⟩
      case' Break n =>
        cases hlook : oEL n lt with
        | none =>
            have h := set_check f HOL.LN live flive li fi (by trivial) (by simpa [get_clash_tree_fuel,hlook] using he)
            refine ⟨h.1,h.2.1,?_,by simpa [get_live,hlook] using h.2.2.1,h.2.2.2⟩
            exact ⟨by simpa [get_live,hlook,← h.2.2.1] using h.2.1,by simpa only [get_writes,sptree.union] using hi⟩
        | some pair =>
            obtain ⟨names,exits⟩ := pair
            have hmem : List.Mem (names,exits) lt := by
              exact (oel_mem n lt (names,exits) hlook)
            have h := set_check f exits live flive li fi (hlt _ hmem).2 (by simpa [get_clash_tree_fuel,hlook] using he)
            refine ⟨h.1,h.2.1,?_,by simpa [get_live,hlook] using h.2.2.1,h.2.2.2⟩
            exact ⟨by simpa [get_live,hlook,← h.2.2.1] using h.2.1,by simpa only [get_writes,sptree.union] using hi⟩
      case' Continue n =>
        cases hlook : oEL n lt with
        | none =>
            have h := set_check f HOL.LN live flive li fi (by trivial) (by simpa [get_clash_tree_fuel,hlook] using he)
            refine ⟨h.1,h.2.1,?_,by simpa [get_live,hlook] using h.2.2.1,h.2.2.2⟩
            exact ⟨by simpa [get_live,hlook,← h.2.2.1] using h.2.1,by simpa only [get_writes,sptree.union] using hi⟩
        | some pair =>
            obtain ⟨names,exits⟩ := pair
            have h := set_check f names live flive li fi (hlt _ (oel_mem n lt (names,exits) hlook)).1
              (by simpa [get_clash_tree_fuel,hlook] using he)
            refine ⟨h.1,h.2.1,?_,by simpa [get_live,hlook] using h.2.2.1,h.2.2.2⟩
            exact ⟨by simpa [get_live,hlook,← h.2.2.1] using h.2.1,by simpa only [get_writes,sptree.union] using hi⟩
      case' Alloc n cuts =>
        obtain ⟨m,fm,hm,hdlt⟩ := seq_check f _ _ live flive li fi he
        have hm := set_check f (sptree.union cuts.1 cuts.2) live flive m fm
          (wf_union _ _ hc.1 hc.2) hm
        have h := check_clash_tree_delta f [] [n] m fm li fi ⟨hm.1,hm.2.2.2,hm.2.1,hdlt⟩
        have heq : li = get_live bits (.Alloc n cuts) live lt := by
          simpa only [get_live,numset_list_delete,word_alloc.numset_list_insert,hm.2.2.1] using h.2.2.2.1
        exact ⟨h.1,h.2.1,⟨heq ▸ h.2.1,by simpa only [get_writes,sptree.union] using hi⟩,heq,h.2.2.2.2⟩
      case' FFI index p1 n1 p2 n2 cuts =>
        obtain ⟨m,fm,hm,hdlt⟩ := seq_check f _ _ live flive li fi he
        have hm := set_check f (sptree.union cuts.1 cuts.2) live flive m fm
          (wf_union _ _ hc.1 hc.2) hm
        have h := check_clash_tree_delta f [] [p1,n1,p2,n2] m fm li fi ⟨hm.1,hm.2.2.2,hm.2.1,hdlt⟩
        have heq : li = get_live bits (.FFI index p1 n1 p2 n2 cuts) live lt := by
          simpa only [get_live,numset_list_delete,word_alloc.numset_list_insert,hm.2.2.1] using h.2.2.2.1
        exact ⟨h.1,h.2.1,⟨heq ▸ h.2.1,by simpa only [get_writes,sptree.union] using hi⟩,heq,h.2.2.2.2⟩
      case' Install r1 r2 r3 r4 r5 cuts =>
        obtain ⟨m,fm,hm,hdlt⟩ := seq_check f _ _ live flive li fi he
        obtain ⟨d,fd,hbot,hset⟩ := seq_check f _ _ live flive m fm hm
        have hbot := check_clash_tree_delta f [r1] [] live flive d fd ⟨hw,hd,hi,hbot⟩
        have hm := set_check f (sptree.union cuts.1 cuts.2) d fd m fm
          (wf_union _ _ hc.1 hc.2) hset
        have h := check_clash_tree_delta f [] [r5,r4,r3,r2,r1] m fm li fi ⟨hm.1,hm.2.2.2,hm.2.1,hdlt⟩
        have heq : li = get_live bits (.Install r1 r2 r3 r4 r5 cuts) live lt := by
          simpa only [get_live,sptree.list_insert,numset_list_delete,word_alloc.numset_list_insert,hm.2.2.1] using h.2.2.2.1
        exact ⟨h.1,h.2.1,⟨heq ▸ h.2.1,inj_writes f [r1] live hbot.2.2.1⟩,heq,h.2.2.2.2⟩
      case' Call ret dest args handler =>
        cases ret with
        | none =>
            have h := set_check f (word_alloc.numset_list_insert args HOL.LN) live flive li fi
              (numset_list_insert_swap args 0 HOL.LN (by trivial)).1 he
            refine ⟨h.1,h.2.1,?_,h.2.2.1,h.2.2.2⟩
            change INJ f (sptree.domain (word_alloc.numset_list_insert args HOL.LN)) UNIV ∧ _
            exact ⟨h.2.2.1 ▸ h.2.1,by simpa only [get_writes,sptree.union] using hi⟩
        | some ret =>
            obtain ⟨vs,cuts,p,l1,l2⟩ := ret
            have hwcuts : wf_names cuts := by cases handler <;> exact hc.1
            have hprog : wf_cutsets p := by cases handler <;> exact hc.2.1
            have hcut := wf_union cuts.1 cuts.2 hwcuts.1 hwcuts.2
            have hswap : sptree.union cuts.2 cuts.1 = sptree.union cuts.1 cuts.2 :=
              union_comm cuts.2 cuts.1 hwcuts.2 hwcuts.1
            have hargs := (numset_list_insert_swap args 0 HOL.LN (by trivial)).1
            have hvs := (numset_list_insert_swap vs 0 (sptree.union cuts.1 cuts.2) hcut).1
            cases handler with
            | none =>
                obtain ⟨m,fm,hrest,hset⟩ := seq_check f _ _ live flive li fi he
                have h := set_check f _ _ _ li fi (wf_union _ _ hcut hargs) hset
                obtain ⟨b,fb,hp,hret⟩ := seq_check f _ _ live flive m fm hrest
                have hret := set_check f _ _ _ m fm hvs hret
                have hp := ih p lt live flive b fb (by simp at hsize; omega) hc.2.1 hw hlt hd hi hp
                refine ⟨h.1,h.2.1,?_,h.2.2.1,h.2.2.2⟩
                simp only [colouring_ok,hswap]
                exact ⟨h.2.2.1 ▸ h.2.1,hret.2.2.1 ▸ hret.2.1,hp.2.2.1,True.intro⟩
            | some handler =>
                obtain ⟨v,q,k1,k2⟩ := handler
                obtain ⟨a,fa,b,fb,hret,hhandler,hset⟩ := branch_some_check f _ _ _ live flive li fi he
                have h := set_check f (sptree.union (sptree.union cuts.1 cuts.2)
                    (word_alloc.numset_list_insert args HOL.LN)) live flive li fi
                    (wf_union _ _ hcut hargs) hset
                obtain ⟨pb,fpb,hp,hret⟩ := seq_check f _ _ live flive a fa hret
                have hret := set_check f _ _ _ a fa hvs hret
                obtain ⟨qb,fqb,hq,hhandler⟩ := seq_check f _ _ live flive b fb hhandler
                have hhandler := set_check f _ _ _ b fb (wf_insert _ v () hcut) hhandler
                have hp := ih p lt live flive pb fpb (by simp at hsize; omega) hc.2.1 hw hlt hd hi hp
                have hq := ih q lt live flive qb fqb (by simp at hsize; omega) hc.2.2 hw hlt hd hi hq
                refine ⟨h.1,h.2.1,?_,h.2.2.1,h.2.2.2⟩
                simp only [colouring_ok,hswap]
                exact ⟨h.2.2.1 ▸ h.2.1,hret.2.2.1 ▸ hret.2.1,hp.2.2.1,
                  hhandler.2.2.1 ▸ hhandler.2.1,hq.2.2.1⟩
      case' ShareInst op v e => cases op
      all_goals try simp [get_clash_tree_fuel] at he
      all_goals try (apply delta_result bits _ lt f live flive li fi _ _ hw hd hi he)
      all_goals try rfl
      all_goals try (simp only [get_live,get_writes,numset_list_delete,word_alloc.numset_list_insert,
        domain_insert,domain_numset_list_insert,HOL.LIST_TO_SET,List.mem_cons,List.not_mem_nil,
        sptree.domain,HOL.EMPTY,HOL.INSERT,HOL.UNION,false_or,or_false,or_comm,or_left_comm,or_assoc])
      all_goals try (rw [insert_reads _ _ (wf_delete _ _ hw)])
      all_goals try (rw [insert_reads _ _ hw])
      all_goals try (simp only [reduceCtorEq,decide_false,decide_true,Bool.false_or,Bool.or_false,Bool.true_or,ite_true,ite_false])
      all_goals try (rw [insert_reads _ _ (wf_delete _ _ hw)])
      all_goals try (rw [insert_reads _ _ (wf_insert _ _ _ hw)])
      all_goals try (funext k; apply propext; simp [get_writes,domain_insert,
        domain_numset_list_insert,HOL.LIST_TO_SET,HOL.INSERT,HOL.UNION,sptree.domain,HOL.EMPTY])
      all_goals try apply tree_ext
      all_goals try (solve | repeat' first | assumption | apply wf_union | apply wf_insert | apply wf_delete | apply wf_get_live_exp)
      all_goals try
        intro k
        simp only [Aux.lookup_union,Aux.lookup_insert,Aux.lookup_delete]
        grind

end

/- HOL4: ∀bits prog lt f live flive livein flivein. wf_cutsets prog ∧ wf live ∧ EVERY (λ(n,e). wf n ∧ wf e) lt ∧ domain flive = IMAGE f (domain live) ∧ INJ f (domain live) UNIV ∧ check_clash_tree f (get_clash_tree bits prog lt) live flive = SOME (livein,flivein) ⇒ hide (wf livein ∧ INJ f (domain livein) UNIV ∧ colouring_ok bits f prog live lt ∧ livein = get_live bits prog live lt ∧ domain flivein = IMAGE f (domain livein)) -/
theorem clash_tree_colouring_ok : ∀ (bits : Nat) (prog : wordLang.prog) (lt : List (HOL.num_map Unit × HOL.num_map Unit)) (f : Nat → Nat) (live flive livein flivein : HOL.num_set), wf_cutsets prog ∧ sptree.wf live ∧ (∀ p, List.Mem p lt → sptree.wf p.1 ∧ sptree.wf p.2) ∧ sptree.domain flive = HOL.IMAGE f (sptree.domain live) ∧ HOL.INJ f (sptree.domain live) HOL.UNIV ∧ check_clash_tree f (get_clash_tree bits prog lt) live flive = some (livein,flivein) → hide (sptree.wf livein ∧ HOL.INJ f (sptree.domain livein) HOL.UNIV ∧ colouring_ok bits f prog live lt ∧ livein = get_live bits prog live lt ∧ sptree.domain flivein = HOL.IMAGE f (sptree.domain livein)) := by
  rintro bits prog lt f live flive livein flivein ⟨hc,hw,hlt,hd,hi,he⟩
  exact Aux.M12PartA.clash_fuel (sizeOf prog) bits prog lt f live flive livein flivein
    (Nat.le_refl _) hc hw hlt hd hi he
/- HOL4: ∀c p ls ls'. get_forced c p (ls++ls') = get_forced c p ls ++ ls' -/
theorem get_forced_tail_split : ∀ c p ls ls', get_forced c p (ls ++ ls') = get_forced c p ls ++ ls' := by
  intro c p ls ls'
  exact Aux.M12PartA.forced_append _ c p ls ls'
/- HOL4: EVERY P (get_forced c p ls) ⇔ EVERY P (get_forced c p []) ∧ EVERY P ls -/
theorem EVERY_get_forced : ∀ P c p ls, HOL.EVERY P (get_forced c p ls) ↔ HOL.EVERY P (get_forced c p []) ∧ HOL.EVERY P ls := by
  intro P c p ls
  have he := get_forced_tail_split c p [] ls
  simp only [List.nil_append] at he
  rw [he]
  simp [Aux.EVERY_iff, or_imp, forall_and]
/- HOL4: ∀c prog ls. EVERY (λx,y. x ≠ y) ls ⇒ EVERY (λx,y. x ≠ y) (get_forced c prog ls) -/
theorem get_forced_pairwise_distinct : ∀ c prog ls, HOL.EVERY (fun p => p.1 ≠ p.2) ls → HOL.EVERY (fun p => p.1 ≠ p.2) (get_forced c prog ls) := by
  intro c prog ls h
  exact Aux.M12PartA.forced_distinct _ c prog ls h
/- HOL4: ∀bits prog lt c. isa_bits c = bits ⇒ EVERY (λx,y. in_clash_tree (get_clash_tree bits prog lt) x ∧ in_clash_tree (get_clash_tree bits prog lt) y) (get_forced c prog []) -/
theorem _root_.Aux.M12PartA.every_append {α : Type} (P : α → Prop) (xs ys : List α) :
    HOL.EVERY P (xs ++ ys) ↔ HOL.EVERY P xs ∧ HOL.EVERY P ys := by
  simp [Aux.EVERY_iff,List.mem_append,or_imp,forall_and]

theorem _root_.Aux.M12PartA.forced_in_tree (fuel bits : Nat) (prog : wordLang.prog)
    (lt : List (HOL.num_set × HOL.num_set)) (c : asm.asm_config) (hc : asm.isa_bits c = bits) :
    HOL.EVERY (fun p : Nat × Nat =>
      reg_allocProof.in_clash_tree (get_clash_tree_fuel fuel bits prog lt) p.1 ∧
      reg_allocProof.in_clash_tree (get_clash_tree_fuel fuel bits prog lt) p.2)
      (get_forced_fuel fuel c prog []) := by
  induction fuel generalizing prog lt with
  | zero => trivial
  | succ fuel ih =>
      have trans (p : wordLang.prog) (lt' : List (HOL.num_set × HOL.num_set))
          (P : Nat → Prop)
          (hf : ∀ x, reg_allocProof.in_clash_tree (get_clash_tree_fuel fuel bits p lt') x → P x) :
          HOL.EVERY (fun q : Nat × Nat => P q.1 ∧ P q.2) (get_forced_fuel fuel c p []) := by
        apply (Aux.EVERY_iff _ _).mpr
        intro q hq
        have hh := (Aux.EVERY_iff _ _).mp (ih p lt') q hq
        exact ⟨hf _ hh.1,hf _ hh.2⟩
      have happ (p : wordLang.prog) (xs : List (Nat × Nat)) :
          get_forced_fuel fuel c p xs = get_forced_fuel fuel c p [] ++ xs := by
        simpa only [List.nil_append] using Aux.M12PartA.forced_append fuel c p [] xs
      cases prog with
      | Inst i =>
          clear happ trans ih
          cases i
          case' Arith a => cases a
          case' FP fp => cases fp
          all_goals simp only [get_forced_fuel,get_clash_tree_fuel]
          all_goals repeat' first | split | (simp_all [get_delta_inst,reg_allocProof.in_clash_tree,
            HOL.EVERY,HOL.MEM,Aux.EVERY_iff])
      | MustTerminate p => exact ih p lt
      | Loop ns p es =>
          exact trans p ((ns,es)::lt) _ (fun x hx => Or.inr (Or.inr (Or.inl hx)))
      | Seq p q =>
          simp only [get_forced_fuel]
          rw [happ]
          rw [Aux.M12PartA.every_append]
          exact ⟨trans p lt _ (fun x hx => Or.inl hx),
            trans q lt _ (fun x hx => Or.inr hx)⟩
      | If cmp r ri p q =>
          cases ri <;> simp only [get_forced_fuel] <;> rw [happ] <;>
            rw [Aux.M12PartA.every_append]
          all_goals exact ⟨
            trans p lt _ (fun x hx => Or.inr (Or.inl hx)),
            trans q lt _ (fun x hx => Or.inr (Or.inr (Or.inl hx)))⟩
      | Call ret dest args handler =>
          cases ret with
          | none => trivial
          | some ret =>
              obtain ⟨vs,ns,p,a,b⟩ := ret
              cases handler with
              | none => exact trans p lt _ (fun x hx => Or.inr (Or.inr hx))
              | some handler =>
                  obtain ⟨v,q,c,d⟩ := handler
                  simp only [get_forced_fuel]
                  rw [happ]
                  rw [Aux.M12PartA.every_append]
                  exact ⟨trans q lt _ (fun x hx => Or.inr (Or.inl (Or.inr hx))),
                    trans p lt _ (fun x hx => Or.inl (Or.inr hx))⟩
      | _ => trivial

theorem get_forced_in_get_clash_tree : ∀ (bits : Nat) (prog : wordLang.prog) (lt : List (HOL.num_set × HOL.num_set)) (c : asm.asm_config), asm.isa_bits c = bits → HOL.EVERY (fun p : Nat × Nat => reg_allocProof.in_clash_tree (get_clash_tree bits prog lt) p.1 ∧ reg_allocProof.in_clash_tree (get_clash_tree bits prog lt) p.2) (get_forced c prog []) := by
  intro bits prog lt c hc
  exact Aux.M12PartA.forced_in_tree (sizeOf prog) bits prog lt c hc
/- HOL4: ∀alg spillcosts k heu_moves tree forced fs. EVERY (λr1,r2. in_clash_tree tree r1 ∧ in_clash_tree tree r2) forced ⇒ ∃spcol livein flivein. select_reg_alloc alg spillcosts k heu_moves tree forced fs = M_success spcol ∧ check_clash_tree (sp_default spcol) tree LN LN = SOME (livein,flivein) ∧ (∀r. in_clash_tree tree r ⇒ r IN domain spcol ∧ if is_phy_var r then sp_default spcol r = r DIV 2 else if is_stack_var r then k ≤ sp_default spcol r else T) ∧ (∀r. r IN domain spcol ⇒ in_clash_tree tree r) ∧ EVERY (λr1,r2. sp_default spcol r1 = sp_default spcol r2 ⇒ r1 = r2) forced -/
theorem select_reg_alloc_correct : ∀ (alg k : Nat) (spillcosts : Option (HOL.num_map Nat)) (heu_moves : List (Nat × Nat × Nat)) (tree : reg_alloc.clash_tree) (forced : List (Nat × Nat)) (fs : HOL.num_set), HOL.EVERY (fun p : Nat × Nat => reg_allocProof.in_clash_tree tree p.1 ∧ reg_allocProof.in_clash_tree tree p.2) forced → ∃ spcol : HOL.num_map Nat, ∃ livein flivein : HOL.num_set, select_reg_alloc alg spillcosts k heu_moves tree forced fs = .M_success spcol ∧ check_clash_tree (sp_default spcol) tree HOL.LN HOL.LN = some (livein,flivein) ∧ (∀ r, reg_allocProof.in_clash_tree tree r → r ∈ sptree.domain spcol ∧ if is_phy_var r then sp_default spcol r = r / 2 else if is_stack_var r then k ≤ sp_default spcol r else True) ∧ (∀ r, r ∈ sptree.domain spcol → reg_allocProof.in_clash_tree tree r) ∧ HOL.EVERY (fun p : Nat × Nat => sp_default spcol p.1 = sp_default spcol p.2 → p.1 = p.2) forced := by
  intro alg k spillcosts heu_moves tree forced fs hf
  unfold select_reg_alloc
  split
  · exact linear_scanProof.linear_scan_reg_alloc_correct k heu_moves tree forced hf
  · exact reg_allocProof.reg_alloc_correct _ spillcosts k heu_moves tree forced fs hf
/- HOL4: ∀bits fc c alg prog k col_opt (st:('a,'c,'ffi) wordSem$state). bits = dimindex (:'a) ∧ isa_bits c = bits ∧ even_starting_locals st.locals ∧ wf_cutsets prog ⇒ ∃perm'. let (res,rst) = evaluate(prog,st with permute:=perm') in if (res = SOME Error) then T else let (res',rcst) = evaluate(word_alloc bits fc c alg k prog col_opt,st) in res = res' ∧ word_state_eq_rel rst rcst ∧ case res of NONE => T | SOME (Break _) => T | SOME (Continue _) => T | SOME _ => rst.locals = rcst.locals -/
theorem _root_.Aux.M12PartA.colouring_double (bits : Nat) (f : Nat → Nat)
    (prog : wordLang.prog) (live : HOL.num_set) (lt : List (HOL.num_set × HOL.num_set))
    (h : colouring_ok bits f prog live lt) : colouring_ok bits (fun x => 2 * f x) prog live lt := by
  have hi (s : HOL.set Nat) (h : HOL.INJ f s HOL.UNIV) : HOL.INJ (fun x => 2 * f x) s HOL.UNIV := by
    refine ⟨fun _ _ => True.intro,?_⟩
    intro a b ha hb he
    change 2 * f a = 2 * f b at he
    exact h.2 a b ha hb (by omega)
  cases prog with
  | MustTerminate p => exact Aux.M12PartA.colouring_double bits f p live lt h
  | Seq p q => exact ⟨hi _ h.1,Aux.M12PartA.colouring_double bits f q live lt h.2.1,
      Aux.M12PartA.colouring_double bits f p _ lt h.2.2⟩
  | If c n ri p q => exact ⟨hi _ h.1,Aux.M12PartA.colouring_double bits f p live lt h.2.1,
      Aux.M12PartA.colouring_double bits f q live lt h.2.2⟩
  | Loop ns p es => exact ⟨hi _ h.1,hi _ h.2.1,Aux.M12PartA.colouring_double bits f p ns ((ns,es)::lt) h.2.2⟩
  | Call ret dest args handler =>
      cases hret : ret with
      | none =>
          simp only [hret] at h
          exact ⟨hi _ h.1,hi _ h.2⟩
      | some ret =>
          simp only [hret] at h
          obtain ⟨vs,ns,p,a,b⟩ := ret
          cases hh : handler with
          | none =>
              simp only [hh] at h
              exact ⟨hi _ h.1,hi _ h.2.1,Aux.M12PartA.colouring_double bits f p live lt h.2.2.1,True.intro⟩
          | some handler =>
              simp only [hh] at h
              obtain ⟨v,q,c,d⟩ := handler
              exact ⟨hi _ h.1,hi _ h.2.1,Aux.M12PartA.colouring_double bits f p live lt h.2.2.1,
                hi _ h.2.2.2.1,Aux.M12PartA.colouring_double bits f q live lt h.2.2.2.2⟩
  | _ => exact ⟨hi _ h.1,hi _ h.2⟩
termination_by structural prog

theorem word_alloc_correct {α C F : Type} : ∀ (bits fc alg k : Nat) (c : asm.asm_config) (prog : wordLang.prog) (col_opt : Option (HOL.num_map Nat)) (st : wordSem.state α C F), bits = HOL.dimindex α ∧ asm.isa_bits c = bits ∧ even_starting_locals st.locals ∧ wf_cutsets prog → ∃ perm' : Nat → Nat → Nat, (let q := evaluate (prog,{st with permute := perm'}); let q' := evaluate (word_alloc bits fc c alg k prog col_opt,st); if q.1 = some .Error then True else q.1 = q'.1 ∧ word_state_eq_rel q.2 q'.2 ∧ match q.1 with | none => True | some (.Break _) => True | some (.Continue _) => True | some _ => q.2.locals = q'.2.locals) := by
  rintro bits fc alg k c prog col_opt st ⟨hb,hc,heven,hw⟩
  have run (f : Nat → Nat) (hcol : colouring_ok bits f prog HOL.LN [])
      (hfix : ∀ n, is_phy_var n → f n = n) :
      ∃ perm' : Nat → Nat → Nat,
        let q := evaluate (prog,{st with permute := perm'})
        let q' := evaluate (apply_colour f prog,st)
        if q.1 = some .Error then True else q.1 = q'.1 ∧ word_state_eq_rel q.2 q'.2 ∧
          match q.1 with
          | none => True
          | some (.Break _) => True
          | some (.Continue _) => True
          | some _ => q.2.locals = q'.2.locals := by
    have hr : strong_locals_rel f (sptree.domain (get_live bits prog HOL.LN [])) st.locals st.locals := by
      intro n v _ hv
      rw [hfix n (heven n ((Aux.domain_iff _ _).mpr ⟨v,hv⟩))]
      exact hv
    obtain ⟨perm,h⟩ := evaluate_apply_colour bits prog st st f HOL.LN []
      ⟨hb,hcol,by simp [word_state_eq_rel],hr⟩
    refine ⟨perm,?_⟩
    dsimp only at h ⊢
    by_cases herr : (evaluate (prog,{st with permute := perm})).1 = some .Error
    · rw [if_pos herr]; trivial
    · rw [if_neg herr]
      rcases h with hh | ⟨hres,hstate,hrest⟩
      · exact False.elim (herr hh)
      · refine ⟨hres,hstate,?_⟩
        cases hq : (evaluate (prog,{st with permute := perm})).1 with
        | none => trivial
        | some r => cases r <;> first | trivial | simpa only [hq] using hrest
  have checked (f : Nat → Nat) (li fi : HOL.num_set)
      (hcheck : check_clash_tree f (get_clash_tree bits prog []) HOL.LN HOL.LN = some (li,fi)) :
      colouring_ok bits f prog HOL.LN [] := by
    have hnil : ∀ (p : HOL.num_set × HOL.num_set), List.Mem p [] → sptree.wf p.1 ∧ sptree.wf p.2 := by
      intro p hp
      cases hp
    have himage : sptree.domain (HOL.LN : HOL.num_set) = HOL.IMAGE f (sptree.domain (HOL.LN : HOL.num_set)) := by
      funext n
      apply propext
      simp [sptree.domain,HOL.IMAGE,HOL.EMPTY]
    have hinj : HOL.INJ f (sptree.domain (HOL.LN : HOL.num_set)) HOL.UNIV :=
      ⟨fun _ _ => True.intro,fun _ _ h => False.elim h⟩
    have h := clash_tree_colouring_ok bits prog [] f HOL.LN HOL.LN li fi
      ⟨hw,True.intro,hnil,himage,hinj,hcheck⟩
    exact h.2.2.1
  have horacle (p : wordLang.prog)
      (ho : oracle_colour_ok k col_opt (get_clash_tree bits prog []) prog (get_forced c prog []) = some p) :
      ∃ perm' : Nat → Nat → Nat,
        let q := evaluate (prog,{st with permute := perm'})
        let q' := evaluate (p,st)
        if q.1 = some .Error then True else q.1 = q'.1 ∧ word_state_eq_rel q.2 q'.2 ∧
          match q.1 with
          | none => True
          | some (.Break _) => True
          | some (.Continue _) => True
          | some _ => q.2.locals = q'.2.locals := by
    cases col_opt with
    | none => simp [oracle_colour_ok] at ho
    | some col =>
        unfold oracle_colour_ok at ho
        cases hcheck : check_clash_tree (total_colour col) (get_clash_tree bits prog []) HOL.LN HOL.LN with
        | none => simp [hcheck] at ho
        | some q =>
            obtain ⟨li,fi⟩ := q
            simp only [hcheck] at ho
            split at ho
            next he =>
              cases ho
              exact run (total_colour col) (checked _ li fi hcheck) (by
                intro n hn
                cases hv : sptree.lookup n col with
                | none => simp [total_colour,hv,hn]
                | some v =>
                    have h := (Aux.EVERY_iff _ _).mp he.1 (n,v) (Aux.M12PartA.lookup_mem_alist col n v hv)
                    simp only [if_pos hn] at h
                    simp only [total_colour,hv]
                    unfold is_phy_var at hn
                    omega)
            next => simp at ho
  unfold word_alloc
  dsimp only
  cases ho : oracle_colour_ok k col_opt (get_clash_tree bits prog []) prog (get_forced c prog []) with
  | some p => exact horacle p ho
  | none =>
      generalize hh : get_heuristics alg fc prog = heur
      obtain ⟨moves,costs⟩ := heur
      obtain ⟨col,li,fi,hsel,hcheck,hcolour,hdom,_⟩ := select_reg_alloc_correct alg k costs moves
        (get_clash_tree bits prog []) (get_forced c prog []) (get_stack_only bits prog)
        (get_forced_in_get_clash_tree bits prog [] c hc)
      rw [hsel]
      have hcol := Aux.M12PartA.colouring_double bits (sp_default col) prog HOL.LN [] (checked _ li fi hcheck)
      have hfun : (fun x => 2 * sp_default col x) = total_colour col :=
        funext (fun x => (Aux.M12PartA.colour_double col x).symm)
      rw [hfun] at hcol
      apply run _ hcol
      intro n hn
      cases hv : sptree.lookup n col with
      | none => simp [total_colour,hv,hn]
      | some v =>
          have h := (hcolour n (hdom n ((Aux.domain_iff _ _).mpr ⟨v,hv⟩))).2
          rw [if_pos hn] at h
          rw [Aux.M12PartA.colour_double,h]
          unfold is_phy_var at hn
          omega
/- HOL4: apply_colour_exp I exp = exp -/
theorem apply_colour_exp_I : ∀ exp, apply_colour_exp HOL.I exp = exp := by
  intro exp
  induction exp using wordLang.exp.rec (motive_2 := fun es => es.map (apply_colour_exp HOL.I) = es) with
  | Const w => simp [apply_colour_exp]
  | Var n => simp [apply_colour_exp, HOL.I]
  | Lookup n => simp [apply_colour_exp]
  | Load e ih => simp [apply_colour_exp, ih]
  | Op op es ih =>
      simp [apply_colour_exp, ih]
  | Shift sh e1 e2 ih1 ih2 => simp [apply_colour_exp, ih1, ih2]
  | nil => rfl
  | cons e es ih1 ih2 => simp [ih1, ih2]
/- HOL4: live_store_rel ls st tt ∧ set ls ⊆ set ls' ⇒ live_store_rel ls' st tt -/
theorem live_store_rel_less {κ α : Type} : live_store_rel ls st tt ∧ HOL.SUBSET (HOL.LIST_TO_SET ls) (HOL.LIST_TO_SET ls') → live_store_rel ls' st tt := by
  rintro ⟨hrel, hsub⟩ n hn
  apply hrel n
  intro hm
  exact hn (hsub n hm)
/- HOL4: live_store_rel ls sstore tstore ∧ ¬MEM s ls ⇒ FLOOKUP tstore s = FLOOKUP sstore s -/
theorem live_store_rel_FLOOKUP_store {κ α : Type} : live_store_rel ls sstore tstore ∧ ¬ List.Mem s ls → HOL.FLOOKUP tstore s = HOL.FLOOKUP sstore s := by
  rintro ⟨hrel, hs⟩
  exact (hrel s hs).symm
/- HOL4: get_var x st = SOME v ∧ strong_locals_rel I (x INSERT live) st.locals t ⇒ get_var x (st with <|locals:=t;store:=tstore|>) = SOME v -/
theorem strong_locals_rel_I_get_var {α C F : Type} (st : wordSem.state α C F) (t : HOL.num_map (word_loc α)) (tstore : HOL.fmap stackLang.store_name (word_loc α)) (x : Nat) (v : word_loc α) (live : HOL.set Nat) : get_var x st = some v ∧ strong_locals_rel (fun z => z) (HOL.INSERT x live) st.locals t → get_var x {st with locals := t, store := tstore} = some v := by
  rintro ⟨hx, hrel⟩
  unfold get_var at hx ⊢
  simpa [HOL.INSERT] using hrel x v (Or.inl rfl) hx
/- HOL4: get_var x st = SOME v ∧ strong_locals_rel I (x INSERT live) st.locals t ⇒ get_var x (st with <|locals:=t|>) = SOME v -/
theorem strong_locals_rel_I_get_var' {α C F : Type} (st : wordSem.state α C F) (t : HOL.num_map (word_loc α)) (x : Nat) (v : word_loc α) (live : HOL.set Nat) : get_var x st = some v ∧ strong_locals_rel (fun z => z) (HOL.INSERT x live) st.locals t → get_var x {st with locals := t} = some v := by
  rintro ⟨hx, hrel⟩
  unfold get_var at hx ⊢
  simpa [HOL.INSERT] using hrel x v (Or.inl rfl) hx
/- HOL4: ∀st exp res. word_exp st exp = SOME res ∧ strong_locals_rel I (domain (union (get_live_exp exp) live)) st.locals t ∧ live_store_rel nlive st.store tstore ∧ nlive_store nlive exp ⇒ word_exp (st with <| locals := t; store := tstore |>) exp = SOME res -/
theorem _root_.Aux.M12PartA.word_exp_store {α C F : Type} (st : wordSem.state α C F)
    (ts : HOL.fmap stackLang.store_name (word_loc α)) (ns : List stackLang.store_name)
    (hr : live_store_rel ns st.store ts) (exp : wordLang.exp) :
    nlive_store ns exp → word_exp {st with store := ts} exp = word_exp st exp := by
  induction exp using wordLang.exp.rec
    (motive_2 := fun es => (∀ e ∈ es, nlive_store ns e) →
      es.map (word_exp {st with store := ts}) = es.map (word_exp st)) with
  | Const w => intro _; simp only [word_exp]
  | Var n => intro _; simp only [word_exp,get_var]
  | Lookup n =>
      intro hn
      simp only [nlive_store] at hn
      simpa only [word_exp,get_store] using (hr n hn).symm
  | Load e ih =>
      intro hn
      simp only [nlive_store] at hn
      simp only [word_exp,ih hn]
      cases word_exp st e with
      | none => rfl
      | some v => cases v <;> rfl
  | Op op es ih =>
      intro hn
      simp only [nlive_store] at hn
      simp only [word_exp,ih hn]
  | Shift sh a b iha ihb =>
      intro hn
      simp only [nlive_store] at hn
      simp only [word_exp,iha hn.1,ihb hn.2]
  | nil _ => rfl
  | cons e es ihe ihes hn =>
      simp only [List.map_cons]
      rw [ihe (hn e (by simp)),ihes (fun e he => hn e (by simp [he]))]

theorem strong_locals_rel_I_word_exp {α C F : Type} : ∀ (st : wordSem.state α C F) (exp : wordLang.exp) (res : word_loc α) (live : HOL.num_set) (t : HOL.num_map (word_loc α)) (nlive : List stackLang.store_name) (tstore : HOL.fmap stackLang.store_name (word_loc α)), word_exp st exp = some res ∧ strong_locals_rel (fun z => z) (sptree.domain (sptree.union (get_live_exp exp) live)) st.locals t ∧ live_store_rel nlive st.store tstore ∧ nlive_store nlive exp → word_exp {st with locals := t, store := tstore} exp = some res := by
  rintro st exp res live t nlive tstore ⟨he,hr,hs,hn⟩
  have hlocal : strong_locals_rel HOL.I (sptree.domain (get_live_exp exp)) st.locals t := by
    intro n v hnv hv
    apply hr n v _ hv
    rw [Aux.M12PartA.domain_union]
    exact Or.inl hnv
  have he' := apply_colour_exp_lemma st {st with locals := t} exp HOL.I res
    ⟨he,by simp [word_state_eq_rel],hlocal⟩
  rw [apply_colour_exp_I] at he'
  change word_exp {{st with locals := t} with store := tstore} exp = some res
  rw [Aux.M12PartA.word_exp_store {st with locals := t} tstore nlive hs exp hn]
  exact he'
/- HOL4: strong_locals_rel f live s t ∧ n ∉ live ⇒ strong_locals_rel f live (insert n v s) t -/
theorem strong_locals_rel_insert_notin : strong_locals_rel f live s t ∧ ¬ live n → strong_locals_rel f live (sptree.insert n v s) t := by
  rintro ⟨hrel, hn⟩ m w hm hw
  by_cases hmn : m = n
  · subst m
    simp [Aux.lookup_insert] at hw
    exact False.elim (hn hm)
  · rw [Aux.lookup_insert_ne _ _ _ _ hmn] at hw
    exact hrel m w hm hw
/- HOL4: ∀ls live st t vs. (∀x. MEM x ls ⇒ x ∈ live) ∧ strong_locals_rel I live st.locals t ∧ get_vars ls st = SOME vs ⇒ get_vars ls (st with locals:=t) = SOME vs -/
theorem strong_locals_rel_I_get_vars' {α C F : Type} : ∀ (ls : List Nat) live (st : wordSem.state α C F) t vs, (∀ x, List.Mem x ls → x ∈ live) ∧ strong_locals_rel (fun z => z) live st.locals t ∧ get_vars ls st = some vs → get_vars ls {st with locals := t} = some vs := by
  rintro ls live st t vs ⟨hl, hr, he⟩
  simpa using strong_locals_rel_get_vars ls vs (fun z => z) live st {st with locals := t} ⟨hr, hl, he⟩
/- HOL4: strong_locals_rel I (domain (FST cutset) ∪ domain (SND cutset)) stl t ∧ cut_envs cutset stl = SOME x ⇒ cut_envs cutset t = SOME x -/
theorem strong_locals_rel_I_cut_envs {α : Type} (cutset : wordLang.cutsets) (stl t : HOL.num_map α) (x : HOL.num_map α × HOL.num_map α) : strong_locals_rel (fun z => z) (HOL.UNION (sptree.domain cutset.1) (sptree.domain cutset.2)) stl t ∧ cut_envs cutset stl = some x → cut_envs cutset t = some x := by
  rintro ⟨hr, he⟩
  unfold cut_envs at he ⊢
  cases h1 : cut_names cutset.1 stl <;> cases h2 : cut_names cutset.2 stl <;> simp [h1, h2] at he
  rw [Aux.M12PartA.cut_names_identity cutset.1 stl t _ (fun n v hn hv => hr n v (Or.inl hn) hv) h1]
  rw [Aux.M12PartA.cut_names_identity cutset.2 stl t _ (fun n v hn hv => hr n v (Or.inr hn) hv) h2]
  simpa using he
/- HOL4: strong_locals_rel I (domain (FST cutset) ∪ domain (SND cutset)) st.locals t ∧ cut_env cutset st.locals = SOME x ⇒ cut_env cutset t = SOME x -/
theorem strong_locals_rel_I_cut_env {α C F : Type} (cutset : wordLang.cutsets) (st : wordSem.state α C F) (t : HOL.num_map (word_loc α)) (x : HOL.num_map (word_loc α)) : strong_locals_rel (fun z => z) (HOL.UNION (sptree.domain cutset.1) (sptree.domain cutset.2)) st.locals t ∧ cut_env cutset st.locals = some x → cut_env cutset t = some x := by
  rintro ⟨hr, he⟩
  unfold cut_env at he ⊢
  cases h : cut_envs cutset st.locals with
  | none => simp [h] at he
  | some p => rw [strong_locals_rel_I_cut_envs cutset st.locals t p ⟨hr, h⟩]; simpa [h] using he
/- HOL4: (set ls) SUBSET domain st.locals ⇒ ∃z. get_vars ls st = SOME z ∧ z = MAP (λx. THE (lookup x st.locals)) ls -/
theorem get_vars_eq {α C F : Type} (ls : List Nat) (st : wordSem.state α C F) : HOL.SUBSET (HOL.LIST_TO_SET ls) (sptree.domain st.locals) → ∃ z, get_vars ls st = some z ∧ z = List.map (fun x => (sptree.lookup x st.locals).getD (HOL.ARB : word_loc α)) ls := by
  induction ls with
  | nil => intro _; exact ⟨[], rfl, rfl⟩
  | cons a ls ih =>
      intro hs
      obtain ⟨v, hv⟩ := (Aux.mem_domain st.locals a).mp (hs a (by simp [HOL.LIST_TO_SET]))
      obtain ⟨vs, hvs, he⟩ := ih (fun n hn => hs n (List.mem_cons_of_mem _ hn))
      exact ⟨v :: vs, by simp [get_vars, get_var, hv, hvs], by simp [hv, he]⟩
/- HOL4: ∀ls. (∃z. get_vars ls st = SOME z) ⇔ set ls ⊆ domain st.locals -/
theorem get_vars_exists {α C F : Type} (st : wordSem.state α C F) : ∀ ls, (∃ z, get_vars ls st = some z) ↔ HOL.SUBSET (HOL.LIST_TO_SET ls) (sptree.domain st.locals) := by
  intro ls
  constructor
  · induction ls with
    | nil => rintro _ n hn; cases hn
    | cons a ls ih =>
        rintro ⟨z, hz⟩ n hn
        cases ha : get_var a st <;> cases ht : get_vars ls st <;> simp [get_vars, ha, ht] at hz
        rcases List.mem_cons.mp hn with rfl | hn
        · exact (Aux.mem_domain _ _).mpr ⟨_, ha⟩
        · exact ih ⟨_, ht⟩ n hn
  · intro hs
    obtain ⟨z, hz, _⟩ := get_vars_eq ls st hs
    exact ⟨z, hz⟩
/- HOL4: strong_locals_rel I (live DELETE p) A B ∧ v = v' ⇒ strong_locals_rel I live (insert p v A) (insert p v' B) -/
theorem strong_locals_rel_I_insert_insert : strong_locals_rel (fun z => z) (HOL.DELETE live p) A B ∧ v = v' → strong_locals_rel (fun z => z) live (sptree.insert p v A) (sptree.insert p v' B) := by
  rintro ⟨hr, rfl⟩
  exact strong_locals_rel_insert ⟨⟨fun _ _ => trivial, fun _ _ _ _ h => h⟩, hr⟩
/- HOL4: rst with <|locals := t; store := tstore|> = rst with <|locals := t'; store := tstore'|> ⇔ t = t' ∧ tstore = tstore' -/
theorem st_eq {α C F : Type} (rst : wordSem.state α C F) (t t' : HOL.num_map (word_loc α)) (tstore tstore' : HOL.fmap stackLang.store_name (word_loc α)) : ({rst with locals := t, store := tstore} = {rst with locals := t', store := tstore'}) ↔ t = t' ∧ tstore = tstore' := by
  constructor
  · intro h
    cases h
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rfl
/- HOL4: live_store_rel [] st tt -/
theorem live_store_rel_NIL {κ α : Type} (sstore tstore : HOL.fmap κ α) : live_store_rel [] sstore tstore ↔ sstore = tstore := by
  constructor
  · intro h
    exact Aux.fmap_ext (fun n => h n (fun hm => nomatch hm))
  · rintro rfl n _; rfl
/- HOL4: live_store_rel ls st st -/
theorem live_store_rel_refl : live_store_rel ls st st := by
  intro n _
  simp [HOL.FLOOKUP]
/- HOL4: (st with store := t).store = t -/
theorem with_same_store {α C F : Type} (st : wordSem.state α C F) : {st with store := st.store} = st := by
  rfl
/- HOL4: (st with locals := t).locals = t -/
theorem with_same_locals {α C F : Type} (st : wordSem.state α C F) : {st with locals := st.locals} = st := by
  rfl
/- HOL4: ∀bits (st:('a,'c,'ffi) wordSem$state) t tstore names body exit_names live nlive lt prog' livein nlivein res rst. strong_locals_rel I (domain livein) st.locals t ∧ live_store_rel nlivein st.store tstore ∧ evaluate (Loop names body exit_names, st) = (res,rst) ∧ flat_exp_conventions body ∧ remove_dead bits (Loop names body exit_names) live nlive lt = (prog',livein,nlivein) ∧ nlivein = [] ∧ res ≠ SOME Error ∧ (∀(st':('a,'c,'ffi) wordSem$state) t' tstore' prog'' livein' nlivein' res' rst'. strong_locals_rel I (domain livein') st'.locals t' ∧ live_store_rel nlivein' st'.store tstore' ∧ evaluate (body,st') = (res',rst') ∧ remove_dead bits body names [] ((names,exit_names)::lt) = (prog'',livein',nlivein') ∧ res' ≠ SOME Error ⇒ ∃t'' tstore''. evaluate (prog'',st' with <|locals := t'; store := tstore'|>) = (res',rst' with <|locals := t''; store := tstore''|>) ∧ (case res' of NONE => strong_locals_rel I (domain names) rst'.locals t'' ∧ live_store_rel [] rst'.store tstore'' | SOME (Break n) => rst'.store = tstore'' ∧ (case oEL n ((names,exit_names)::lt) of SOME (_,exit_names) => strong_locals_rel I (domain exit_names) rst'.locals t'' | NONE => T) | SOME (Continue n) => rst'.store = tstore'' ∧ (case oEL n ((names,exit_names)::lt) of SOME (names,_) => strong_locals_rel I (domain names) rst'.locals t'' | NONE => T) | SOME _ => rst'.locals = t'' ∧ rst'.store = tstore'')) ⇒ ∃t' tstore'. evaluate (prog', st with <|locals := t; store := tstore|>) = (res, rst with <|locals := t'; store := tstore'|>) ∧ (case res of NONE => strong_locals_rel I (domain live) rst.locals t' ∧ live_store_rel nlive rst.store tstore' | SOME (Break n) => rst.store = tstore' ∧ (case oEL n lt of SOME (_,exit_names) => strong_locals_rel I (domain exit_names) rst.locals t' | NONE => T) | SOME (Continue n) => rst.store = tstore' ∧ (case oEL n lt of SOME (names,_) => strong_locals_rel I (domain names) rst.locals t' | NONE => T) | SOME _ => rst.locals = t' ∧ rst.store = tstore') -/
theorem evaluate_remove_dead_Loop_helper {α C F : Type} :
  ∀ (bits : Nat) (st : wordSem.state α C F) (t : HOL.num_map (word_loc α)) (tstore : HOL.fmap stackLang.store_name (word_loc α)) (names : HOL.num_map Unit) (body : wordLang.prog) (exit_names : HOL.num_map Unit) (live : HOL.num_set) (nlive : List stackLang.store_name) (lt : List (HOL.num_set × HOL.num_set)) (prog' : wordLang.prog) (livein : HOL.num_set) (nlivein : List stackLang.store_name) (res : Option (wordSem.result α)) (rst : wordSem.state α C F),
  strong_locals_rel (fun z => z) (sptree.domain livein) st.locals t ∧ live_store_rel nlivein st.store tstore ∧ evaluate ((.Loop names body exit_names), st) = (res,rst) ∧ flat_exp_conventions body ∧ remove_dead bits (.Loop names body exit_names) live nlive lt = (prog',livein,nlivein) ∧ nlivein = [] ∧ res ≠ some .Error ∧
    (∀ (st' : wordSem.state α C F) (t' : HOL.num_map (word_loc α)) (tstore' : HOL.fmap stackLang.store_name (word_loc α)) (prog'' : wordLang.prog) (livein' : HOL.num_set) (nlivein' : List stackLang.store_name) (res' : Option (wordSem.result α)) (rst' : wordSem.state α C F),
      strong_locals_rel (fun z => z) (sptree.domain livein') st'.locals t' ∧
      live_store_rel nlivein' st'.store tstore' ∧
      evaluate (body, st') = (res',rst') ∧
      remove_dead bits body names [] ((names,exit_names)::lt) = (prog'',livein',nlivein') ∧
      res' ≠ some .Error →
      ∃ t'' tstore'',
        evaluate (prog'', {st' with locals := t', store := tstore'}) = (res', {rst' with locals := t'', store := tstore''}) ∧
        match res' with
        | none => strong_locals_rel (fun z => z) (sptree.domain names) rst'.locals t'' ∧ live_store_rel [] rst'.store tstore''
        | some (.Break n) => rst'.store = tstore'' ∧ (match oEL n ((names,exit_names)::lt) with | none => True | some (_, exit_names) => strong_locals_rel (fun z => z) (sptree.domain exit_names) rst'.locals t'')
        | some (.Continue n) => rst'.store = tstore'' ∧ (match oEL n ((names,exit_names)::lt) with | none => True | some (names, _) => strong_locals_rel (fun z => z) (sptree.domain names) rst'.locals t'')
        | some _ => rst'.locals = t'' ∧ rst'.store = tstore'') → ∃ t' tstore',
    evaluate (prog', {st with locals := t, store := tstore}) = (res, {rst with locals := t', store := tstore'}) ∧
    match res with
    | none => strong_locals_rel (fun z => z) (sptree.domain live) rst.locals t' ∧ live_store_rel nlive rst.store tstore'
    | some (.Break n) => rst.store = tstore' ∧ (match oEL n lt with | none => True | some (_, exit_names) => strong_locals_rel (fun z => z) (sptree.domain exit_names) rst.locals t')
    | some (.Continue n) => rst.store = tstore' ∧ (match oEL n lt with | none => True | some (names, _) => strong_locals_rel (fun z => z) (sptree.domain names) rst.locals t')
    | some _ => rst.locals = t' ∧ rst.store = tstore' := by
  rintro bits st t tstore names body exits live nlive lt prog' livein nlivein res rst
    ⟨hr,hs,he,_,hd,_,hne,hb⟩
  rw [Aux.M12PartA.remove_dead_Loop] at hd
  cases hd
  replace hs := (live_store_rel_NIL _ _).mp hs
  subst hs
  have hLN : ∀ (n : Nat), ¬ sptree.domain (HOL.LN : HOL.num_map Unit) n := by
    intro n hn
    obtain ⟨v,hv⟩ := (Aux.domain_iff _ _).mp hn
    rw [Aux.lookup_LN] at hv
    cases hv
  have hcutI : ∀ (ns : HOL.num_map Unit) (s : wordSem.state α C F) (t env : HOL.num_map (word_loc α)),
      strong_locals_rel (fun z => z) (sptree.domain ns) s.locals t →
      cut_env (ns,HOL.LN) s.locals = some env → cut_env (ns,HOL.LN) t = some env := by
    intro ns s t env hr hc
    exact strong_locals_rel_I_cut_env (ns,HOL.LN) s t env
      ⟨fun n v hn hv => hr n v (hn.elim id (fun h => (hLN n h).elim)) hv,hc⟩
  obtain ⟨c,hc⟩ : ∃ c, st.clock = c := ⟨_,rfl⟩
  induction c using Nat.strongRecOn generalizing st t res rst with
  | ind c ih =>
    rw [evaluate] at he ⊢
    cases hcut : cut_env (names,HOL.LN) st.locals with
    | none =>
        simp only [hcut] at he
        cases he
        exact absurd rfl hne
    | some env =>
        have hcut' := hcutI names st t env hr hcut
        simp only [hcut] at he
        simp only [hcut']
        generalize hev : evaluate (body,{st with locals := env}) = q at he
        obtain ⟨r1,u⟩ := q
        by_cases hE : r1 = some .Error
        · subst hE
          simp only [fix_clock,cont_loop,exit_loop,if_false,reduceCtorEq,Option.some.injEq,
            Prod.mk.injEq] at he
          exact absurd he.1.symm hne
        obtain ⟨t2,ts2,hev',hpost⟩ := hb {st with locals := env} env st.store
          (remove_dead bits body names [] ((names,exits)::lt)).1 _ _ r1 u
          ⟨fun _ _ _ h => h,live_store_rel_refl,hev,rfl,hE⟩
        have hcase : (cont_loop r1 ∧ u.store = ts2 ∧
              strong_locals_rel (fun z => z) (sptree.domain names) u.locals t2) ∨
            (¬ cont_loop r1 ∧ r1 ≠ some (.Break 0)) ∨ r1 = some (.Break 0) := by
          cases r1 with
          | none => exact Or.inl ⟨trivial,(live_store_rel_NIL _ _).mp hpost.2,hpost.1⟩
          | some r =>
              cases r with
              | Continue n =>
                  cases n with
                  | zero => exact Or.inl ⟨rfl,hpost.1,hpost.2⟩
                  | succ n => exact Or.inr (Or.inl ⟨by simp [cont_loop],by simp⟩)
              | Break n =>
                  cases n with
                  | zero => exact Or.inr (Or.inr rfl)
                  | succ n => exact Or.inr (Or.inl ⟨by simp [cont_loop],by simp⟩)
              | _ => exact Or.inr (Or.inl ⟨by simp [cont_loop],by simp⟩)
        rcases hcase with ⟨hl,hstore,hrel⟩ | ⟨hl,hbk⟩ | hbk
        · subst hstore
          simp only [fix_clock,hl,if_true] at he
          simp only [hev',fix_clock,hl,if_true]
          by_cases hz : min st.clock u.clock = 0
          · simp only [hz,if_true,flush_state] at he ⊢
            cases he
            exact ⟨HOL.LN,HOL.FEMPTY,rfl,rfl,rfl⟩
          · simp only [hz,if_false] at he ⊢
            exact ih (min st.clock u.clock - 1) (by omega) _ t2 res rst he hne hrel rfl
        · simp only [fix_clock,hl,hbk,if_false] at he
          simp only [hev',fix_clock,hl,hbk,if_false]
          cases he
          exact ⟨t2,ts2,rfl,by
            cases r1 with
            | none => exact (hl trivial).elim
            | some r =>
                cases r with
                | Break n =>
                    cases n with
                    | zero => exact (hbk rfl).elim
                    | succ n => exact hpost
                | Continue n =>
                    cases n with
                    | zero => exact (hl rfl).elim
                    | succ n => exact hpost
                | _ => exact hpost⟩
        · subst hbk
          obtain ⟨hstore,hrel⟩ := hpost
          subst hstore
          simp only [fix_clock,cont_loop,if_false,if_true,cut_state] at he
          simp only [hev',fix_clock,cont_loop,if_false,if_true,cut_state]
          cases hx : cut_env (exits,HOL.LN) u.locals with
          | none =>
              simp only [hx,Option.map_none] at he
              cases he
              exact absurd rfl hne
          | some e2 =>
              have hx' := hcutI exits u t2 e2 hrel hx
              simp only [hx,Option.map_some] at he
              simp only [hx',Option.map_some]
              cases he
              exact ⟨e2,u.store,rfl,fun _ _ _ h => h,live_store_rel_refl⟩
/- HOL4: ∀bits prog live nlive lt prog' livein nlivein st t tstore res rst.
  bits = dimindex (:'a) /\ strong_locals_rel I (domain livein) st.locals t /\
  live_store_rel nlivein st.store tstore /\ evaluate (prog,st) = (res,rst) /\ flat_exp_conventions prog /\
  remove_dead bits prog live nlive lt = (prog',livein,nlivein) /\ res <> SOME Error ==>
  ∃t' tstore'. evaluate (prog',st with <|locals := t; store := tstore|>) =
    (res,rst with <|locals := t'; store := tstore'|>) /\
    case res of
      NONE => strong_locals_rel I (domain live) rst.locals t' /\ live_store_rel nlive rst.store tstore'
    | SOME (Result v11 v12) => rst.locals = t' /\ rst.store = tstore'
    | SOME (Exception v13 v14) => rst.locals = t' /\ rst.store = tstore'
    | SOME (Break n) => rst.store = tstore' /\ (case LLOOKUP lt n of NONE => T | SOME (v1,exit_names) => strong_locals_rel I (domain exit_names) rst.locals t')
    | SOME (Continue n') => rst.store = tstore' /\ (case LLOOKUP lt n' of NONE => T | SOME (names,v2) => strong_locals_rel I (domain names) rst.locals t')
    | SOME TimeOut => rst.locals = t' /\ rst.store = tstore'
    | SOME NotEnoughSpace => rst.locals = t' /\ rst.store = tstore'
    | SOME (FinalFFI v17) => rst.locals = t' /\ rst.store = tstore'
    | SOME Error => rst.locals = t' /\ rst.store = tstore' -/
theorem evaluate_remove_dead {α C F : Type} :
  ∀ (bits : Nat) (prog : wordLang.prog) (live : HOL.num_set) (nlive : List stackLang.store_name) (lt : List (HOL.num_set × HOL.num_set)) (prog' : wordLang.prog) (livein : HOL.num_set) (nlivein : List stackLang.store_name) (st : wordSem.state α C F) (t : HOL.num_map (word_loc α)) (tstore : HOL.fmap stackLang.store_name (word_loc α)) (res : Option (wordSem.result α)) (rst : wordSem.state α C F),
  bits = HOL.dimindex α ∧ strong_locals_rel (fun z => z) (sptree.domain livein) st.locals t ∧ live_store_rel nlivein st.store tstore ∧ evaluate (prog,st) = (res,rst) ∧ flat_exp_conventions prog ∧ remove_dead bits prog live nlive lt = (prog',livein,nlivein) ∧ res ≠ some .Error → ∃ t' tstore',
    evaluate (prog', {st with locals := t, store := tstore}) = (res, {rst with locals := t', store := tstore'}) ∧
    match res with
    | none => strong_locals_rel (fun z => z) (sptree.domain live) rst.locals t' ∧ live_store_rel nlive rst.store tstore'
    | some (.Result _ _) => rst.locals = t' ∧ rst.store = tstore'
    | some (.Exception _ _) => rst.locals = t' ∧ rst.store = tstore'
    | some (.Break n) => rst.store = tstore' ∧ (match oEL n lt with | none => True | some (_, exit_names) => strong_locals_rel (fun z => z) (sptree.domain exit_names) rst.locals t')
    | some (.Continue n) => rst.store = tstore' ∧ (match oEL n lt with | none => True | some (names, _) => strong_locals_rel (fun z => z) (sptree.domain names) rst.locals t')
    | some .TimeOut => rst.locals = t' ∧ rst.store = tstore'
    | some .NotEnoughSpace => rst.locals = t' ∧ rst.store = tstore'
    | some (.FinalFFI _) => rst.locals = t' ∧ rst.store = tstore'
    | some .Error => rst.locals = t' ∧ rst.store = tstore' := by
  rintro bits prog live nlive lt prog' livein nlivein st t tstore res rst ⟨hb,hl,hs,he,hf,hr,hne⟩
  obtain ⟨t',ts',h1,h2⟩ := Aux.M12PartJ.remove_dead_sim bits hb (sizeOf prog) prog (Nat.le_refl _)
    live nlive lt prog' livein nlivein hf hr st t tstore res rst
    ((Aux.M12PartJ.agree_domain _ _ _).mpr hl) hs he hne
  refine ⟨t',ts',h1,?_⟩
  cases res with
  | none => exact ⟨(Aux.M12PartJ.agree_domain _ _ _).mp h2.1,h2.2⟩
  | some r =>
    cases r with
    | Break n =>
      refine ⟨h2.1,?_⟩
      have h3 := h2.2
      cases ho : oEL n lt with
      | none => trivial
      | some p => rw [ho] at h3; exact (Aux.M12PartJ.agree_domain _ _ _).mp h3
    | Continue n =>
      refine ⟨h2.1,?_⟩
      have h3 := h2.2
      cases ho : oEL n lt with
      | none => trivial
      | some p => rw [ho] at h3; exact (Aux.M12PartJ.agree_domain _ _ _).mp h3
    | _ => exact h2
/- HOL4: push_env envs (case h of NONE => NONE | SOME (n,p,a,b) => SOME (n,FST (remove_dead bits p live nlive lt),a,b)) st = push_env envs h st -/
theorem push_env_remove_dead {α C F : Type} (envs : HOL.num_map (word_loc α) × HOL.num_map (word_loc α)) (h : Option (Nat × wordLang.prog × Nat × Nat)) (bits : Nat) (live : HOL.num_set) (nlive : List stackLang.store_name) (lt : List (HOL.num_set × HOL.num_set)) (st : wordSem.state α C F) :
  push_env envs (match h with | none => none | some (n,p,a,b) => some (n,(remove_dead bits p live nlive lt).1,a,b)) st = push_env envs h st := by
  cases h with
  | none => rfl
  | some q => obtain ⟨n,p,a,b⟩ := q; rfl
/- HOL4: ∀bits prog st rst res. bits = dimindex (:'a) /\ flat_exp_conventions prog /\ evaluate (prog,st) = (res,rst) /\ res ≠ SOME Error ⇒ ∃t'. evaluate(remove_dead_prog bits prog,st) = (res,rst with locals := t') /\ (case res of NONE => T | SOME (Result v8 v9) => rst.locals = t' | SOME (Exception v10 v11) => rst.locals = t' | SOME (Break v12) => T | SOME (Continue v13) => T | SOME TimeOut => rst.locals = t' | SOME NotEnoughSpace => rst.locals = t' | SOME (FinalFFI v14) => rst.locals = t' | SOME Error => rst.locals = t') -/
theorem evaluate_remove_dead_prog {α C F : Type} : ∀ (bits : Nat) (prog : wordLang.prog) (st : wordSem.state α C F) (rst : wordSem.state α C F) (res : Option (wordSem.result α)), bits = HOL.dimindex α ∧ flat_exp_conventions prog ∧ evaluate (prog,st) = (res,rst) ∧ res ≠ some .Error → ∃ t',
  evaluate (remove_dead_prog bits prog,st) = (res,{rst with locals := t'}) ∧
  (match res with
  | none => True
  | some (.Break _) => True
  | some (.Continue _) => True
  | some _ => rst.locals = t') := by
  rintro bits prog st rst res ⟨hb,hflat,hev,herr⟩
  generalize hr : remove_dead bits prog HOL.LN [] [] = tr
  obtain ⟨p,livein,nlivein⟩ := tr
  have hrel : strong_locals_rel (fun z => z) (sptree.domain livein) st.locals st.locals :=
    fun _ _ _ h => h
  obtain ⟨t',ts',he,hm⟩ := evaluate_remove_dead bits prog HOL.LN [] [] p livein nlivein st
    st.locals st.store res rst ⟨hb,hrel,live_store_rel_refl,hev,hflat,hr,herr⟩
  have hs : rst.store = ts' := by
    cases res with
    | none => exact (live_store_rel_NIL _ _).mp hm.2
    | some r => cases r <;> simp only at hm <;> first | exact hm.1 | exact hm.2
  subst ts'
  have hst : {st with locals := st.locals, store := st.store} = st := by cases st; rfl
  rw [hst] at he
  refine ⟨t',?_,?_⟩
  · change evaluate ((remove_dead bits prog HOL.LN [] []).1,st) = _
    rw [hr]
    exact he
  · cases res with
    | none => trivial
    | some r => cases r <;> first | trivial | exact hm.1
/- HOL4: ∀ls ssa na ls' ssa' na'. list_next_var_rename ls ssa na = (ls',ssa',na') ⇒ let len = LENGTH ls in ALL_DISTINCT ls' /\ ls' = MAP (λx. 4*x+na) (COUNT_LIST len) /\ na' = na + 4*len -/
theorem list_next_var_rename_lemma_1 (ls : List Nat) (ssa : HOL.num_map Nat) (na : Nat) (ls' : List Nat) (ssa' : HOL.num_map Nat) (na' : Nat) : list_next_var_rename ls ssa na = (ls',ssa',na') → HOL.ALL_DISTINCT ls' ∧ ls' = List.map (fun x => 4*x+na) (List.range ls.length) ∧ na' = na + 4*ls.length := by
  induction ls generalizing ssa na ls' ssa' na' with
  | nil => intro he; cases he; simp [HOL.ALL_DISTINCT]
  | cons a xs ih =>
      intro he
      generalize hq : list_next_var_rename xs (sptree.insert a na ssa) (na + 4) = q
      obtain ⟨ys,ss,nn⟩ := q
      obtain ⟨_,hm,hn⟩ := ih _ _ _ _ _ hq
      simp only [list_next_var_rename,next_var_rename,hq] at he
      cases he
      have hl : na :: ys = (List.range (xs.length + 1)).map (fun x => 4*x+na) := by
        rw [hm,List.range_succ_eq_map]
        simp only [List.map_cons,List.map_map,Nat.mul_zero,Nat.zero_add]
        congr 1
        apply List.map_congr_left
        intro i hi
        dsimp
        omega
      refine ⟨?_,hl,by simp only [List.length_cons]; omega⟩
      rw [hl]
      apply (Aux.ALL_DISTINCT_iff _).mpr
      exact Aux.M12PartA.map_nodup _ _ List.nodup_range (by intro a ha b hb he; omega)
/- HOL4: ∀ls ssa na. ALL_DISTINCT ls ⇒ let (ls',ssa',na') = list_next_var_rename ls ssa na in ls' = MAP (λx. THE(lookup x ssa')) ls ∧ domain ssa' = domain ssa ∪ set ls ∧ (∀x. ¬MEM x ls ⇒ lookup x ssa' = lookup x ssa) ∧ (∀x. MEM x ls ⇒ ∃y. lookup x ssa' = SOME y) -/
theorem list_next_var_rename_lemma_2 (ls : List Nat) (ssa : HOL.num_map Nat) (na : Nat) : HOL.ALL_DISTINCT ls → let q := list_next_var_rename ls ssa na; q.1 = List.map (fun x => (sptree.lookup x q.2.1).getD 0) ls ∧ sptree.domain q.2.1 = HOL.UNION (sptree.domain ssa) (HOL.LIST_TO_SET ls) ∧ (∀ x, ¬ List.Mem x ls → sptree.lookup x q.2.1 = sptree.lookup x ssa) ∧ (∀ x, List.Mem x ls → ∃ y, sptree.lookup x q.2.1 = some y) := by
  induction ls generalizing ssa na with
  | nil =>
      intro _
      refine ⟨rfl,?_,fun _ _ => rfl,?_⟩
      · funext n; apply propext; simp [list_next_var_rename,HOL.UNION,HOL.LIST_TO_SET]
      · intro n hn; cases hn
  | cons a xs ih =>
      intro hd
      obtain ⟨ha,hd⟩ := List.nodup_cons.mp ((Aux.ALL_DISTINCT_iff _).mp hd)
      generalize hq : list_next_var_rename xs (sptree.insert a na ssa) (na + 4) = q
      obtain ⟨ys,ss,nn⟩ := q
      have ht := ih (sptree.insert a na ssa) (na + 4) ((Aux.ALL_DISTINCT_iff _).mpr hd)
      rw [hq] at ht
      dsimp only at ht
      have hh : sptree.lookup a ss = some na := by
        rw [ht.2.2.1 a (fun h => ha ((Aux.M12PartA.raw_mem_iff _ _).mp h)),Aux.lookup_insert_same]
      simp only [list_next_var_rename,next_var_rename,hq]
      refine ⟨?_,?_,?_,?_⟩
      · simp only [List.map_cons,hh,Option.getD_some,ht.1]
      · rw [ht.2.1,Aux.M12PartA.domain_insert]
        funext n
        apply propext
        simp [HOL.UNION,HOL.INSERT,HOL.LIST_TO_SET,or_assoc,or_left_comm,or_comm]
      · intro n hn
        have hn' : n ∉ a :: xs := fun h => hn ((Aux.M12PartA.raw_mem_iff _ _).mpr h)
        rw [ht.2.2.1 n (fun h => hn' (by simp [(Aux.M12PartA.raw_mem_iff _ _).mp h])),Aux.lookup_insert]
        exact if_neg (fun he => hn' (by simp [he]))
      · intro n hn
        cases hn with
        | head => exact ⟨na,hh⟩
        | tail _ hn => exact ht.2.2.2 n hn
/- HOL4: ∀ls ssa na ls' ssa' na'. list_next_var_rename ls ssa na = (ls',ssa',na') ==> ALL_DISTINCT ls ⇒ ls' = MAP (λx. THE(lookup x ssa')) ls ∧ domain ssa' = domain ssa ∪ set ls ∧ (∀x. ¬MEM x ls ⇒ lookup x ssa' = lookup x ssa) ∧ (∀x. MEM x ls ⇒ ∃y. lookup x ssa' = SOME y) -/
theorem list_next_var_rename_lemma_2' (ls : List Nat) (ssa : HOL.num_map Nat) (na : Nat) (ls' : List Nat) (ssa' : HOL.num_map Nat) (na' : Nat) : list_next_var_rename ls ssa na = (ls',ssa',na') → HOL.ALL_DISTINCT ls → ls' = List.map (fun x => (sptree.lookup x ssa').getD 0) ls ∧ sptree.domain ssa' = HOL.UNION (sptree.domain ssa) (HOL.LIST_TO_SET ls) ∧ (∀ x, ¬ List.Mem x ls → sptree.lookup x ssa' = sptree.lookup x ssa) ∧ (∀ x, List.Mem x ls → ∃ y, sptree.lookup x ssa' = some y) := by
  intro he hd
  have h := list_next_var_rename_lemma_2 ls ssa na hd
  simpa only [he] using h
/- HOL4: ssa_locals_rel na ssa st.locals cst.locals /\ get_var n st = SOME x ⇒ get_var (option_lookup ssa n) cst = SOME x -/
theorem ssa_locals_rel_get_var {α C F : Type} (na : Nat) (ssa : HOL.num_map Nat) (st : wordSem.state α C F) (cst : wordSem.state α C' F') (n : Nat) (x : word_loc α) : ssa_locals_rel na ssa st.locals cst.locals ∧ get_var n st = some x → get_var (option_lookup ssa n) cst = some x := by
  rintro ⟨hr, hx⟩
  obtain ⟨hd, hb, _⟩ := hr.2 n x hx
  obtain ⟨v, hv⟩ := (Aux.mem_domain _ _).mp hd
  simpa [get_var, option_lookup, hv] using hb
/- HOL4: ∀ls y na ssa st cst. ssa_locals_rel na ssa st.locals cst.locals /\ get_vars ls st = SOME y ⇒ get_vars (MAP (option_lookup ssa) ls) cst = SOME y -/
theorem ssa_locals_rel_get_vars {α C F : Type} (ls : List Nat) (y : List (word_loc α)) (na : Nat) (ssa : HOL.num_map Nat) (st : wordSem.state α C F) (cst : wordSem.state α C' F') : ssa_locals_rel na ssa st.locals cst.locals ∧ get_vars ls st = some y → get_vars (List.map (option_lookup ssa) ls) cst = some y := by
  rintro ⟨hr, he⟩
  apply strong_locals_rel_get_vars ls y (option_lookup ssa) HOL.UNIV st cst
  exact ⟨fun n v _ hv => ssa_locals_rel_get_var na ssa st cst n v ⟨hr, hv⟩, fun _ _ => trivial, he⟩
/- HOL4: ssa_map_ok na ssa /\ ¬is_phy_var na ⇒ ssa_map_ok (na+4) (insert h na ssa) -/
theorem ssa_map_ok_extend (na h : Nat) (ssa : HOL.num_map Nat) : ssa_map_ok na ssa ∧ ¬ is_phy_var na → ssa_map_ok (na+4) (sptree.insert h na ssa) := by
  rintro ⟨hm, hp⟩ x y hy
  rw [Aux.lookup_insert] at hy
  split at hy
  · cases hy; exact ⟨hp, by omega⟩
  · obtain ⟨h1, h2⟩ := hm x y hy
    exact ⟨h1, by omega⟩
/- HOL4: ∀na ssa stloc cstloc n value. ssa_locals_rel na ssa stloc cstloc /\ ssa_map_ok na ssa /\ lookup n stloc = SOME value ⇒ ¬is_phy_var (option_lookup ssa n) /\ option_lookup ssa n < na -/
theorem ssa_locals_rel_option_lookup {α : Type} (na : Nat) (ssa : HOL.num_map Nat) (stloc cstloc : HOL.num_map α) (n : Nat) (value : α) : ssa_locals_rel na ssa stloc cstloc ∧ ssa_map_ok na ssa ∧ sptree.lookup n stloc = some value → ¬ is_phy_var (option_lookup ssa n) ∧ option_lookup ssa n < na := by
  rintro ⟨hr, hm, hv⟩
  obtain ⟨v, he⟩ := (Aux.mem_domain _ _).mp (hr.2 n value hv).1
  simpa [option_lookup, he] using hm n v he
/- HOL4: merge_moves frame properties -/
theorem merge_moves_frame (ls : List Nat) (na : Nat) (ssaL ssaR : HOL.num_map Nat) : is_alloc_var na → let q := merge_moves ls ssaL ssaR na; is_alloc_var q.2.2.1 ∧ na ≤ q.2.2.1 ∧ (ssa_map_ok na ssaL → ssa_map_ok q.2.2.1 q.2.2.2.1) ∧ (ssa_map_ok na ssaR → ssa_map_ok q.2.2.1 q.2.2.2.2) := by
  intro ha
  induction ls with
  | nil => exact ⟨ha, Nat.le_refl _, id, id⟩
  | cons x xs ih =>
      simp only [merge_moves]
      generalize hq : merge_moves xs ssaL ssaR na = q at *
      obtain ⟨l,r,n,sl,sr⟩ := q
      dsimp only at ih
      obtain ⟨hn,hle,hml,hmr⟩ := ih
      have hnp : ¬ is_phy_var n := by unfold is_alloc_var at hn; unfold is_phy_var; omega
      have hn4 : is_alloc_var (n + 4) := by unfold is_alloc_var at *; omega
      have hh : is_alloc_var (n + 4) ∧ na ≤ n + 4 ∧
          (ssa_map_ok na ssaL → ssa_map_ok (n + 4) (sptree.insert x n sl)) ∧
          (ssa_map_ok na ssaR → ssa_map_ok (n + 4) (sptree.insert x n sr)) :=
        ⟨hn4, by omega, fun hm => ssa_map_ok_extend n x sl ⟨hml hm,hnp⟩,
          fun hm => ssa_map_ok_extend n x sr ⟨hmr hm,hnp⟩⟩
      cases hl : sptree.lookup x sl <;> cases hr : sptree.lookup x sr <;>
        simp only [hl,hr] <;> try exact ⟨hn,hle,hml,hmr⟩
      split
      · exact ⟨hn,hle,hml,hmr⟩
      · exact hh
/- HOL4: merge_moves first component properties -/
theorem merge_moves_fst (ls : List Nat) (na : Nat) (ssaL ssaR : HOL.num_map Nat) : let q := merge_moves ls ssaL ssaR na; na ≤ q.2.2.1 ∧ HOL.EVERY (fun x => x.1 < q.2.2.1 ∧ x.1 ≥ na) q.1 ∧ HOL.EVERY (fun x => x.1 < q.2.2.1 ∧ x.1 ≥ na) q.2.1 := by
  induction ls with
  | nil => simp [merge_moves,HOL.EVERY]
  | cons x xs ih =>
      simp only [merge_moves]
      generalize hq : merge_moves xs ssaL ssaR na = q at *
      obtain ⟨l,r,n,sl,sr⟩ := q
      cases hl : sptree.lookup x sl <;> cases hr : sptree.lookup x sr <;>
        simp only [hl,hr] <;> try exact ih
      split
      · exact ih
      · simp only [Aux.EVERY_iff] at ih ⊢
        obtain ⟨hn,hl,hr⟩ := ih
        refine ⟨by omega, ?_, ?_⟩ <;>
          intro p hp <;> rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨by omega, hn⟩
        · obtain ⟨h1,h2⟩ := hl p hp; exact ⟨by omega,h2⟩
        · exact ⟨by omega, hn⟩
        · obtain ⟨h1,h2⟩ := hr p hp; exact ⟨by omega,h2⟩
theorem _root_.Aux.M12PartA.rebind_fresh {α : Type} (n x : Nat)
    (ssa : HOL.num_map Nat) (src tgt : HOL.num_map α) (v : α)
    (hr : ssa_locals_rel n ssa src tgt) (hm : ssa_map_ok n ssa)
    (hv : ∀ w, sptree.lookup x src = some w → v = w) :
    ssa_locals_rel (n+4) (sptree.insert x n ssa) src (sptree.insert n v tgt) := by
  constructor
  · intro a b hab
    rw [Aux.lookup_insert] at hab
    split at hab
    · cases hab
      exact (Aux.domain_iff _ _).mpr ⟨v,Aux.lookup_insert_same _ _ _⟩
    · obtain ⟨w,hw⟩ := (Aux.domain_iff _ _).mp (hr.1 a b hab)
      exact (Aux.domain_iff _ _).mpr ⟨w,by
        rw [Aux.lookup_insert,if_neg (by have := (hm a b hab).2; omega)]
        exact hw⟩
  · intro a w haw
    obtain ⟨hd,hb,hlt⟩ := hr.2 a w haw
    refine ⟨?_,?_,fun h => by have := hlt h; omega⟩
    · rw [Aux.M12PartA.domain_insert]
      exact Or.inr hd
    · rw [Aux.lookup_insert]
      split
      next he =>
        subst a
        simp only [Option.bind_some,Aux.lookup_insert_same]
        exact congrArg some (hv w haw)
      next =>
        obtain ⟨b,hab⟩ := (Aux.domain_iff _ _).mp hd
        rw [hab,Option.bind_some]
        rw [Aux.lookup_insert,if_neg (by have := (hm a b hab).2; omega)]
        simpa only [hab,Option.bind_some] using hb

theorem _root_.Aux.M12PartA.move_head {α C F : Type} (p : Nat) (x y : Nat)
    (moves : List (Nat × Nat)) (st rst : wordSem.state α C F)
    (he : evaluate ((.Move p moves),st) = (none,rst))
    (hy : sptree.domain st.locals y) (hnx : ¬ List.Mem x (moves.map Prod.fst)) :
    evaluate ((.Move p ((x,y)::moves)),st) =
      (none,{rst with locals := sptree.insert x ((sptree.lookup y st.locals).getD (HOL.ARB : word_loc α)) rst.locals}) := by
  rw [evaluate] at he
  split at he
  next hd =>
    cases hg : get_vars (moves.map Prod.snd) st with
    | none => simp [hg] at he
    | some vs =>
        have hrst : rst = set_vars (moves.map Prod.fst) vs st := by
          simpa only [hg,Prod.mk.injEq,true_and] using he.symm
        obtain ⟨vy,hvy⟩ := (Aux.domain_iff _ _).mp hy
        have hd' : HOL.ALL_DISTINCT (x :: moves.map Prod.fst) := by
          rw [Aux.ALL_DISTINCT_iff] at hd ⊢
          exact List.nodup_cons.mpr ⟨fun h => hnx ((Aux.M12PartA.raw_mem_iff _ _).mpr h),hd⟩
        rw [hrst,evaluate]
        simp only [List.map_cons,Prod.fst,Prod.snd,hd',if_pos,get_vars,get_var,hvy,hg,
          set_vars,sptree.alist_insert,Option.getD_some]
  next => simp at he

/- HOL4: ∀ls na ssaL ssaR stL cstL pri. is_alloc_var na ∧ ALL_DISTINCT ls ∧ ssa_map_ok na ssaL ⇒ let (moveL,moveR,na',ssaL',ssaR') = merge_moves ls ssaL ssaR na in (ssa_locals_rel na ssaL stL.locals cstL.locals ⇒ let (resL,rcstL) = evaluate (Move pri moveL,cstL) in resL = NONE ∧ (∀x. ¬MEM x ls ⇒ lookup x ssaL' = lookup x ssaL) ∧ (∀x y. x < na ∧ lookup x cstL.locals = SOME y ⇒ lookup x rcstL.locals = SOME y) ∧ ssa_locals_rel na' ssaL' stL.locals rcstL.locals ∧ word_state_eq_rel cstL rcstL) -/
theorem merge_moves_correctL {α C F C' F' : Type} (ls : List Nat) (na : Nat) (ssaL ssaR : HOL.num_map Nat) (stL : wordSem.state α C F) (cstL : wordSem.state α C' F') (pri : Nat) :
  is_alloc_var na ∧ HOL.ALL_DISTINCT ls ∧ ssa_map_ok na ssaL →
  let q := merge_moves ls ssaL ssaR na
  ssa_locals_rel na ssaL stL.locals cstL.locals →
    let e := evaluate ((.Move pri q.1),cstL)
    e.1 = none ∧
    (∀ x, ¬ List.Mem x ls → sptree.lookup x q.2.2.2.1 = sptree.lookup x ssaL) ∧
    (∀ x y, x < na ∧ sptree.lookup x cstL.locals = some y → sptree.lookup x e.2.locals = some y) ∧
    ssa_locals_rel q.2.2.1 q.2.2.2.1 stL.locals e.2.locals ∧ word_state_eq_rel cstL e.2 := by
  induction ls with
  | nil =>
      rintro ⟨_,_,_⟩
      dsimp only
      intro hr
      simpa [merge_moves,evaluate,HOL.ALL_DISTINCT,get_vars,set_vars,sptree.alist_insert,word_state_eq_rel] using hr
  | cons x xs ih =>
      rintro ⟨ha,hd,hm⟩
      dsimp only
      intro hr
      have hdist := List.nodup_cons.mp ((Aux.ALL_DISTINCT_iff _).mp hd)
      have hnx : ¬ List.Mem x xs := fun h => hdist.1 ((Aux.M12PartA.raw_mem_iff _ _).mp h)
      have hh := ih ⟨ha,(Aux.ALL_DISTINCT_iff _).mpr hdist.2,hm⟩ hr
      have hp := merge_moves_frame xs na ssaL ssaR ha
      have hb := merge_moves_fst xs na ssaL ssaR
      generalize hq : merge_moves xs ssaL ssaR na = qq at hh hp hb
      obtain ⟨l,r,n,sl,sr⟩ := qq
      dsimp only at hh hp hb
      generalize hev : evaluate (.Move pri l,cstL) = er at hh
      obtain ⟨res,est⟩ := er
      obtain ⟨hres,hout,hpres,hrel,hstate⟩ := hh
      cases hres
      have hsame :
          (none : Option (wordSem.result α)) = none ∧
          (∀ y, ¬ List.Mem y (x::xs) → sptree.lookup y sl = sptree.lookup y ssaL) ∧
          (∀ y w, y < na ∧ sptree.lookup y cstL.locals = some w → sptree.lookup y est.locals = some w) ∧
          ssa_locals_rel n sl stL.locals est.locals ∧ word_state_eq_rel cstL est :=
        ⟨rfl,fun y hy => hout y (fun ht => hy (List.Mem.tail _ ht)),hpres,hrel,hstate⟩
      simp only [merge_moves,hq]
      cases hl : sptree.lookup x sl <;> cases hrr : sptree.lookup x sr <;> simp only [hl,hrr]
      all_goals try exact (by simpa only [hev] using hsame)
      next lx rx =>
        split
        · simpa only [hev] using hsame
        · have hxl : sptree.lookup x ssaL = some lx := (hout x hnx).symm.trans hl
          obtain ⟨v,hv⟩ := (Aux.domain_iff _ _).mp (hr.1 x lx hxl)
          have hn : ¬ List.Mem n (l.map Prod.fst) := by
            intro h
            obtain ⟨p,hp',he⟩ := List.mem_map.mp ((Aux.M12PartA.raw_mem_iff _ _).mp h)
            have ht := ((Aux.EVERY_iff _ _).mp hb.2.1) p hp'
            omega
          have he := Aux.M12PartA.move_head pri n lx l cstL est hev
            ((Aux.domain_iff _ _).mpr ⟨v,hv⟩) hn
          rw [he]
          simp only [hv,Option.getD_some]
          refine ⟨True.intro,?_,?_,Aux.M12PartA.rebind_fresh n x sl stL.locals est.locals v hrel (hp.2.2.1 hm) ?_,?_⟩
          · intro y hy
            have hyx : y ≠ x := by intro he; subst y; exact hy (.head xs)
            rw [Aux.lookup_insert,if_neg hyx]
            exact hout y (fun ht => hy (List.Mem.tail _ ht))
          · intro y w hy
            rw [Aux.lookup_insert,if_neg (by have := hp.2.1; omega)]
            exact hpres y w hy
          · intro w hw
            have hh := (hr.2 x w hw).2.1
            simpa only [hxl,Option.bind_some,hv,Option.some.injEq] using hh
          · exact hstate
/- HOL4: ∀ls na ssaL ssaR stR cstR pri. is_alloc_var na ∧ ALL_DISTINCT ls ∧ ssa_map_ok na ssaR ⇒ let (moveL,moveR,na',ssaL',ssaR') = merge_moves ls ssaL ssaR na in (ssa_locals_rel na ssaR stR.locals cstR.locals ⇒ let (resR,rcstR) = evaluate (Move pri moveR,cstR) in resR = NONE ∧ (∀x. ¬MEM x ls ⇒ lookup x ssaR' = lookup x ssaR) ∧ (∀x y. x < na ∧ lookup x cstR.locals = SOME y ⇒ lookup x rcstR.locals = SOME y) ∧ ssa_locals_rel na' ssaR' stR.locals rcstR.locals ∧ word_state_eq_rel cstR rcstR) -/
theorem merge_moves_correctR {α C F C' F' : Type} (ls : List Nat) (na : Nat) (ssaL ssaR : HOL.num_map Nat) (stR : wordSem.state α C F) (cstR : wordSem.state α C' F') (pri : Nat) :
  is_alloc_var na ∧ HOL.ALL_DISTINCT ls ∧ ssa_map_ok na ssaR →
  let q := merge_moves ls ssaL ssaR na
  ssa_locals_rel na ssaR stR.locals cstR.locals →
    let e := evaluate ((.Move pri q.2.1),cstR)
    e.1 = none ∧
    (∀ x, ¬ List.Mem x ls → sptree.lookup x q.2.2.2.2 = sptree.lookup x ssaR) ∧
    (∀ x y, x < na ∧ sptree.lookup x cstR.locals = some y → sptree.lookup x e.2.locals = some y) ∧
    ssa_locals_rel q.2.2.1 q.2.2.2.2 stR.locals e.2.locals ∧ word_state_eq_rel cstR e.2 := by
  intro h
  have hh := merge_moves_correctL ls na ssaR ssaL stR cstR pri h
  rw [Aux.M12PartA.merge_swap ls ssaL ssaR na] at hh
  exact hh
/- HOL4: let (moveL,moveR,na',ssaL',ssaR') = merge_moves ls ssaL ssaR na in domain ssaL' = domain ssaL ∧ domain ssaR' = domain ssaR ∧ (∀x. MEM x ls ∧ x ∈ domain (inter ssaL ssaR) ⇒ lookup x ssaL' = lookup x ssaR') -/
theorem merge_moves_frame2 (ls : List Nat) (na : Nat) (ssaL ssaR : HOL.num_map Nat) : let q := merge_moves ls ssaL ssaR na; sptree.domain q.2.2.2.1 = sptree.domain ssaL ∧ sptree.domain q.2.2.2.2 = sptree.domain ssaR ∧ (∀ x, List.Mem x ls ∧ x ∈ sptree.domain (sptree.inter ssaL ssaR) → sptree.lookup x q.2.2.2.1 = sptree.lookup x q.2.2.2.2) := by
  induction ls with
  | nil => exact ⟨rfl,rfl,fun _ h => False.elim (List.not_mem_nil h.1)⟩
  | cons x xs ih =>
      simp only [merge_moves]
      generalize hq : merge_moves xs ssaL ssaR na = q at *
      obtain ⟨l,r,n,sl,sr⟩ := q
      dsimp only at ih
      obtain ⟨hdL,hdR,heq⟩ := ih
      have hhead (h : sptree.domain (sptree.inter ssaL ssaR) x) :
          (∃ a, sptree.lookup x sl = some a) ∧ (∃ b, sptree.lookup x sr = some b) := by
        rw [Aux.M12PartA.domain_inter] at h
        exact ⟨(Aux.domain_iff _ _).mp (hdL.symm ▸ h.1), (Aux.domain_iff _ _).mp (hdR.symm ▸ h.2)⟩
      cases hl : sptree.lookup x sl <;> cases hr : sptree.lookup x sr <;> simp only [hl,hr]
      all_goals try
        refine ⟨hdL,hdR,?_⟩
        rintro y ⟨hy,hd⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · have hh := hhead hd; simp_all
        · exact heq y ⟨hy,hd⟩
      next a b =>
        split
        next he =>
          refine ⟨hdL,hdR,?_⟩
          rintro y ⟨hy,hd⟩
          rcases List.mem_cons.mp hy with rfl | hy
          · simp [hl,hr,he]
          · exact heq y ⟨hy,hd⟩
        next he =>
          refine ⟨(Aux.M12PartA.domain_insert_present sl x n a hl).trans hdL,
            (Aux.M12PartA.domain_insert_present sr x n b hr).trans hdR,?_⟩
          rintro y ⟨hy,hd⟩
          by_cases hxy : y = x
          · simp [hxy,Aux.lookup_insert]
          · simp only [Aux.lookup_insert,if_neg hxy]
            exact heq y ⟨(List.mem_cons.mp hy).resolve_left hxy,hd⟩
/- HOL4: let (moveL,moveR,na',ssaL',ssaR') = merge_moves ls ssaL ssaR na in ∀x. ¬MEM x ls ∨ x ∈ domain (inter ssaL ssaR) ⇒ lookup x ssaL' = lookup x ssaL ∧ lookup x ssaR' = lookup x ssaR -/
theorem merge_moves_frame3 (ls : List Nat) (na : Nat) (ssaL ssaR : HOL.num_map Nat) : let q := merge_moves ls ssaL ssaR na; ∀ x, (¬ List.Mem x ls ∨ x ∉ sptree.domain (sptree.inter ssaL ssaR)) → sptree.lookup x q.2.2.2.1 = sptree.lookup x ssaL ∧ sptree.lookup x q.2.2.2.2 = sptree.lookup x ssaR := by
  induction ls with
  | nil => dsimp only [merge_moves]; intro y _; exact ⟨rfl,rfl⟩
  | cons x xs ih =>
      have hd := merge_moves_frame2 xs na ssaL ssaR
      simp only [merge_moves]
      generalize hq : merge_moves xs ssaL ssaR na = q at *
      obtain ⟨l,r,n,sl,sr⟩ := q
      dsimp only at ih hd
      intro y hy
      have ht : ¬ List.Mem y xs ∨ y ∉ sptree.domain (sptree.inter ssaL ssaR) :=
        hy.elim (fun h => Or.inl (fun hm => h (List.mem_cons_of_mem _ hm))) Or.inr
      have hi := ih y ht
      cases hl : sptree.lookup x sl <;> cases hr : sptree.lookup x sr <;> simp only [hl,hr] <;> try exact hi
      split
      · exact hi
      · have hx : sptree.domain (sptree.inter ssaL ssaR) x := by
          rw [Aux.M12PartA.domain_inter,← hd.1,← hd.2.1]
          exact ⟨(Aux.domain_iff _ _).mpr ⟨_,hl⟩,(Aux.domain_iff _ _).mpr ⟨_,hr⟩⟩
        have hxy : y ≠ x := by
          intro he; subst y
          exact hy.elim (fun hm => hm (.head _)) (fun hm => hm hx)
        simpa only [Aux.lookup_insert,if_neg hxy] using hi
/- HOL4: evaluate (Move p moves,st) = (NONE,rst) ∧ y ∈ domain st.locals ∧ ¬MEM y (MAP FST moves) ∧ ¬MEM x (MAP FST moves) ⇒ evaluate (Move p ((x,y)::moves),st) = (NONE,rst with locals := insert x (THE (lookup y st.locals)) rst.locals) -/
theorem mov_eval_head {α C F : Type} (p : Nat) (x y : Nat) (moves : List (Nat × Nat)) (st rst : wordSem.state α C F) : evaluate ((.Move p moves),st) = (none,rst) ∧ y ∈ sptree.domain st.locals ∧ ¬ List.Mem y (List.map Prod.fst moves) ∧ ¬ List.Mem x (List.map Prod.fst moves) → evaluate ((.Move p ((x,y)::moves)),st) = (none,{rst with locals := sptree.insert x ((sptree.lookup y st.locals).getD (HOL.ARB : word_loc α)) rst.locals}) := by
  rintro ⟨he,hy,hny,hnx⟩
  rw [evaluate] at he
  split at he
  next hd =>
    cases hg : get_vars (moves.map Prod.snd) st with
    | none => simp [hg] at he
    | some vs =>
        have hrst : rst = set_vars (moves.map Prod.fst) vs st := by
          simpa only [hg,Prod.mk.injEq,true_and] using he.symm
        obtain ⟨vy,hvy⟩ := (Aux.domain_iff _ _).mp hy
        have hd' : HOL.ALL_DISTINCT (x :: moves.map Prod.fst) := by
          rw [Aux.ALL_DISTINCT_iff] at hd ⊢
          exact List.nodup_cons.mpr ⟨fun h => hnx ((Aux.M12PartA.raw_mem_iff _ _).mpr h),hd⟩
        rw [hrst,evaluate]
        simp only [List.map_cons,Prod.fst,Prod.snd,hd',if_pos,get_vars,get_var,hvy,hg,
          set_vars,sptree.alist_insert,Option.getD_some]
  next => simp at he
/- HOL4: fake_moves frame and correctness properties -/
theorem fake_moves_frame (ls : List Nat) (na : Nat) (ssaL ssaR : HOL.num_map Nat) (prio : Option (Sum Unit Unit)) : is_alloc_var na → let q := fake_moves prio ls ssaL ssaR na; is_alloc_var q.2.2.1 ∧ na ≤ q.2.2.1 ∧ (ssa_map_ok na ssaL → ssa_map_ok q.2.2.1 q.2.2.2.1) ∧ (ssa_map_ok na ssaR → ssa_map_ok q.2.2.1 q.2.2.2.2) := by
  intro ha
  induction ls with
  | nil => exact ⟨ha, Nat.le_refl _, id, id⟩
  | cons x xs ih =>
      simp only [fake_moves]
      generalize hq : fake_moves prio xs ssaL ssaR na = q at *
      obtain ⟨l,r,n,sl,sr⟩ := q
      dsimp only at ih
      obtain ⟨hn,hle,hml,hmr⟩ := ih
      have hnp : ¬ is_phy_var n := by unfold is_alloc_var at hn; unfold is_phy_var; omega
      have hn4 : is_alloc_var (n + 4) := by unfold is_alloc_var at *; omega
      have hh : is_alloc_var (n + 4) ∧ na ≤ n + 4 ∧
          (ssa_map_ok na ssaL → ssa_map_ok (n + 4) (sptree.insert x n sl)) ∧
          (ssa_map_ok na ssaR → ssa_map_ok (n + 4) (sptree.insert x n sr)) :=
        ⟨hn4, by omega, fun hm => ssa_map_ok_extend n x sl ⟨hml hm,hnp⟩,
          fun hm => ssa_map_ok_extend n x sr ⟨hmr hm,hnp⟩⟩
      cases hl : sptree.lookup x sl <;> cases hr : sptree.lookup x sr <;>
        simp only [hl,hr] <;> first | exact ⟨hn,hle,hml,hmr⟩ | exact hh
theorem fake_moves_frame2 (ls : List Nat) (na : Nat) (ssaL ssaR : HOL.num_map Nat) (prio : Option (Sum Unit Unit)) : let q := fake_moves prio ls ssaL ssaR na; sptree.domain q.2.2.2.1 = HOL.UNION (sptree.domain ssaL) (HOL.INTER (HOL.LIST_TO_SET ls) (HOL.UNION (sptree.domain ssaR) (sptree.domain ssaL))) ∧ sptree.domain q.2.2.2.2 = HOL.UNION (sptree.domain ssaR) (HOL.INTER (HOL.LIST_TO_SET ls) (HOL.UNION (sptree.domain ssaR) (sptree.domain ssaL))) ∧ (∀ x, List.Mem x ls ∧ x ∉ sptree.domain (sptree.inter ssaL ssaR) → sptree.lookup x q.2.2.2.1 = sptree.lookup x q.2.2.2.2) := by
  induction ls with
  | nil =>
      simp only [fake_moves]
      refine ⟨?_,?_,fun _ h => False.elim (List.not_mem_nil h.1)⟩ <;>
        funext k <;> apply propext <;> simp [HOL.UNION,HOL.INTER,HOL.LIST_TO_SET]
  | cons x xs ih =>
      simp only [fake_moves]
      generalize hq : fake_moves prio xs ssaL ssaR na = q at *
      obtain ⟨l,r,n,sl,sr⟩ := q
      dsimp only at ih
      obtain ⟨hdL,hdR,heq⟩ := ih
      cases hl : sptree.lookup x sl <;> cases hr : sptree.lookup x sr <;> simp only [hl,hr]
      all_goals refine ⟨?_,?_,?_⟩
      all_goals try
        funext k
        apply propext
        have h1 := congrFun hdL k
        have h2 := congrFun hdR k
        have hx1 := congrFun hdL x
        have hx2 := congrFun hdR x
        have hp1 := Aux.domain_iff sl x
        have hp2 := Aux.domain_iff sr x
        simp only [hl,hr] at hp1 hp2
        simp at hp1 hp2
        simp only [Aux.M12PartA.domain_insert,HOL.UNION,HOL.INTER,HOL.INSERT,HOL.LIST_TO_SET,List.mem_cons] at h1 h2 hx1 hx2 ⊢
        by_cases hk : k = x
        · subst k; grind only
        · grind only
      all_goals
        rintro y ⟨hy,hd⟩
        by_cases hxy : y = x
        · subst y
          first
          | solve | simp [Aux.lookup_insert,hl,hr]
          | apply heq x
            refine ⟨?_,hd⟩
            have h1 := congrFun hdL x
            have h2 := congrFun hdR x
            have hp1 : sptree.domain sl x := (Aux.domain_iff _ _).mpr ⟨_,hl⟩
            have hp2 : sptree.domain sr x := (Aux.domain_iff _ _).mpr ⟨_,hr⟩
            have hn : ¬ (sptree.domain ssaL x ∧ sptree.domain ssaR x) := by
              simpa only [Aux.M12PartA.domain_inter] using hd
            simp only [HOL.UNION,HOL.INTER,HOL.LIST_TO_SET] at h1 h2
            apply Classical.byContradiction
            intro hm
            have hm' : x ∉ xs := hm
            simp only [hm',false_and,or_false] at h1 h2
            exact hn ⟨h1 ▸ hp1,h2 ▸ hp2⟩
        · simpa only [Aux.lookup_insert,if_neg hxy] using heq y ⟨(List.mem_cons.mp hy).resolve_left hxy,hd⟩
theorem fake_moves_frame3 (ls : List Nat) (na : Nat) (ssaL ssaR : HOL.num_map Nat) (prio : Option (Sum Unit Unit)) : let q := fake_moves prio ls ssaL ssaR na; ∀ x, (¬ List.Mem x ls ∨ x ∈ sptree.domain (sptree.inter ssaL ssaR)) → sptree.lookup x q.2.2.2.1 = sptree.lookup x ssaL ∧ sptree.lookup x q.2.2.2.2 = sptree.lookup x ssaR := by
  induction ls with
  | nil => dsimp only [fake_moves]; intro y _; exact ⟨rfl,rfl⟩
  | cons x xs ih =>
      have hd := fake_moves_frame2 xs na ssaL ssaR prio
      simp only [fake_moves]
      generalize hq : fake_moves prio xs ssaL ssaR na = q at *
      obtain ⟨l,r,n,sl,sr⟩ := q
      dsimp only at ih hd
      have hhead (h : sptree.domain (sptree.inter ssaL ssaR) x) :
          (∃ a, sptree.lookup x sl = some a) ∧ (∃ b, sptree.lookup x sr = some b) := by
        rw [Aux.M12PartA.domain_inter] at h
        apply And.intro <;> apply (Aux.domain_iff _ _).mp
        · rw [hd.1]; exact Or.inl h.1
        · rw [hd.2.1]; exact Or.inl h.2
      intro y hy
      have ht : ¬ List.Mem y xs ∨ y ∈ sptree.domain (sptree.inter ssaL ssaR) :=
        hy.elim (fun h => Or.inl (fun hm => h (List.mem_cons_of_mem _ hm))) Or.inr
      have hi := ih y ht
      cases hl : sptree.lookup x sl <;> cases hr : sptree.lookup x sr <;> simp only [hl,hr] <;> try exact hi
      all_goals
        have hxy : y ≠ x := by
          intro he; subst y
          rcases hy with hm | hh
          · exact hm (.head _)
          · have hh' := hhead hh; simp_all
        simpa only [Aux.lookup_insert,if_neg hxy] using hi
theorem _root_.Aux.M12PartA.seq_state {α C F : Type} (p q : wordLang.prog)
    (s t : wordSem.state α C F) (he : evaluate (p,s) = (none,t))
    (hs : word_state_eq_rel s t) : evaluate (.Seq p q,s) = evaluate (q,t) := by
  have hc : t.clock = s.clock := by unfold word_state_eq_rel at hs; omega
  have hd : t.termdep = s.termdep := by unfold word_state_eq_rel at hs; omega
  rw [evaluate,he]
  simp only [fix_clock,← hc,← hd,Nat.min_self]
  rfl

theorem fake_moves_correctL {α C F C' F' : Type} (ls : List Nat) (na : Nat) (ssaL ssaR : HOL.num_map Nat) (stL : wordSem.state α C F) (cstL : wordSem.state α C' F') (prio : Option (Sum Unit Unit)) : is_alloc_var na ∧ HOL.ALL_DISTINCT ls ∧ ssa_map_ok na ssaL → let q := fake_moves prio ls ssaL ssaR na; ssa_locals_rel na ssaL stL.locals cstL.locals → let e := evaluate (q.1,cstL); e.1 = none ∧ (∀ x, ¬ List.Mem x ls → sptree.lookup x q.2.2.2.1 = sptree.lookup x ssaL) ∧ (∀ x y, x < na ∧ sptree.lookup x cstL.locals = some y → sptree.lookup x e.2.locals = some y) ∧ ssa_locals_rel q.2.2.1 q.2.2.2.1 stL.locals e.2.locals ∧ word_state_eq_rel cstL e.2 := by
  induction ls with
  | nil =>
      rintro ⟨_,_,_⟩
      dsimp only
      intro hr
      simp only [fake_moves,evaluate]
      exact ⟨True.intro,fun _ _ => True.intro,fun _ _ h => h.2,hr,by simp [word_state_eq_rel]⟩
  | cons x xs ih =>
      rintro ⟨ha,hd,hm⟩
      dsimp only
      intro hr
      have hdist := List.nodup_cons.mp ((Aux.ALL_DISTINCT_iff _).mp hd)
      have hh := ih ⟨ha,(Aux.ALL_DISTINCT_iff _).mpr hdist.2,hm⟩ hr
      have hp := fake_moves_frame xs na ssaL ssaR prio ha
      generalize hq : fake_moves prio xs ssaL ssaR na = qq at hh hp
      obtain ⟨l,r,n,sl,sr⟩ := qq
      dsimp only at hh hp
      generalize hev : evaluate (l,cstL) = er at hh
      obtain ⟨res,est⟩ := er
      obtain ⟨hres,hout,hpres,hrel,hstate⟩ := hh
      cases hres
      have hpost (v : word_loc α) (hv : ∀ w, sptree.lookup x stL.locals = some w → v = w) :
          let e : Option (wordSem.result α) × wordSem.state α C' F' := (none,set_var n v est)
          e.1 = none ∧
          (∀ y, ¬ List.Mem y (x::xs) → sptree.lookup y (sptree.insert x n sl) = sptree.lookup y ssaL) ∧
          (∀ y w, y < na ∧ sptree.lookup y cstL.locals = some w → sptree.lookup y e.2.locals = some w) ∧
          ssa_locals_rel (n+4) (sptree.insert x n sl) stL.locals e.2.locals ∧ word_state_eq_rel cstL e.2 := by
        refine ⟨rfl,?_,?_,Aux.M12PartA.rebind_fresh n x sl stL.locals est.locals v hrel (hp.2.2.1 hm) hv,?_⟩
        · intro y hy
          have hyx : y ≠ x := by intro he; subst y; exact hy (.head xs)
          rw [Aux.lookup_insert,if_neg hyx]
          exact hout y (fun hy' => hy (List.Mem.tail _ hy'))
        · intro y w hy
          change sptree.lookup y (sptree.insert n v est.locals) = some w
          rw [Aux.lookup_insert,if_neg (by have := hp.2.1; omega)]
          exact hpres y w hy
        · exact hstate
      have hsame :
          (none : Option (wordSem.result α)) = none ∧
          (∀ y, ¬ List.Mem y (x::xs) → sptree.lookup y sl = sptree.lookup y ssaL) ∧
          (∀ y w, y < na ∧ sptree.lookup y cstL.locals = some w → sptree.lookup y est.locals = some w) ∧
          ssa_locals_rel n sl stL.locals est.locals ∧ word_state_eq_rel cstL est :=
        ⟨rfl,fun y hy => hout y (fun ht => hy (List.Mem.tail _ ht)),hpres,hrel,hstate⟩
      simp only [fake_moves,hq]
      cases hl : sptree.lookup x sl <;> cases hrr : sptree.lookup x sr <;> simp only [hl,hrr]
      · simpa only [hev] using hsame
      · rw [Aux.M12PartA.seq_state l (fake_move n) cstL est hev hstate]
        simp only [fake_move,evaluate,inst,assign,word_exp,Option.map_some]
        have hv : ∀ w, sptree.lookup x stL.locals = some w → (word_loc.Word (HOL.i2w 0) : word_loc α) = w := by
          intro w hw
          obtain ⟨hd,_,_⟩ := hrel.2 x w hw
          obtain ⟨b,hb⟩ := (Aux.domain_iff _ _).mp hd
          simp [hl] at hb
        simpa only [eq_self] using hpost _ hv
      · rename_i lx
        obtain ⟨v,hv⟩ := (Aux.domain_iff _ _).mp (hrel.1 x lx hl)
        rw [Aux.M12PartA.seq_state l (.Move (priority prio true) [(n,lx)]) cstL est hev hstate]
        simp only [evaluate,List.map_cons,List.map_nil,Prod.fst,Prod.snd,
          HOL.ALL_DISTINCT,HOL.MEM,List.not_mem_nil,not_false_eq_true,and_self,if_true,
          get_vars,get_var,hv,set_vars,sptree.alist_insert]
        have hval : ∀ w, sptree.lookup x stL.locals = some w → v = w := by
          intro w hw
          have h := (hrel.2 x w hw).2.1
          simp only [hl,Option.bind_some,hv,Option.some.injEq] at h
          exact h
        simpa only [eq_self] using hpost v hval
      · simpa only [hev] using hsame
theorem fake_moves_correctR {α C F C' F' : Type} (ls : List Nat) (na : Nat) (ssaL ssaR : HOL.num_map Nat) (stR : wordSem.state α C F) (cstR : wordSem.state α C' F') (prio : Option (Sum Unit Unit)) : is_alloc_var na ∧ HOL.ALL_DISTINCT ls ∧ ssa_map_ok na ssaR → let q := fake_moves prio ls ssaL ssaR na; ssa_locals_rel na ssaR stR.locals cstR.locals → let e := evaluate (q.2.1,cstR); e.1 = none ∧ (∀ x, ¬ List.Mem x ls → sptree.lookup x q.2.2.2.2 = sptree.lookup x ssaR) ∧ (∀ x y, x < na ∧ sptree.lookup x cstR.locals = some y → sptree.lookup x e.2.locals = some y) ∧ ssa_locals_rel q.2.2.1 q.2.2.2.2 stR.locals e.2.locals ∧ word_state_eq_rel cstR e.2 := by
  intro h
  have hh := fake_moves_correctL ls na ssaR ssaL stR cstR (prio.map Sum.swap) h
  rw [Aux.M12PartA.fake_swap prio ls ssaL ssaR na] at hh
  exact hh
/- HOL4: ssa_locals_rel na ssaR st.locals cst.locals /\ domain ssaL = domain ssaR /\ (∀x. lookup x ssaL = lookup x ssaR) ⇒ ssa_locals_rel na ssaL st.locals cst.locals -/
theorem ssa_eq_rel_swap {α C F : Type} (na : Nat) (ssaL ssaR : HOL.num_map Nat) (st : wordSem.state α C F) (cst : wordSem.state α C' F') :
    ssa_locals_rel na ssaR st.locals cst.locals ∧ sptree.domain ssaL = sptree.domain ssaR ∧ (∀ x, sptree.lookup x ssaL = sptree.lookup x ssaR) → ssa_locals_rel na ssaL st.locals cst.locals := by
  rintro ⟨hr, hd, he⟩
  constructor
  · intro x y hxy; exact hr.1 x y ((he x) ▸ hxy)
  · intro x y hxy
    simpa [hd, he] using hr.2 x y hxy
/- HOL4: ssa_locals_rel na ssa stlocs cstlocs /\ na ≤ na' ⇒ ssa_locals_rel na' ssa stlocs cstlocs -/
theorem ssa_locals_rel_more {α : Type} (na na' : Nat) (ssa : HOL.num_map Nat) (stlocs cstlocs : HOL.num_map α) : ssa_locals_rel na ssa stlocs cstlocs ∧ na ≤ na' → ssa_locals_rel na' ssa stlocs cstlocs := by
  rintro ⟨hrel, hle⟩
  rcases hrel with ⟨h1, h2⟩
  refine ⟨h1, ?_⟩
  intro x y hx
  rcases h2 x y hx with ⟨ha, hb, hc⟩
  exact ⟨ha, hb, fun hz => Nat.lt_of_lt_of_le (hc hz) hle⟩
/- HOL4: ssa_map_ok na ssa /\ na ≤ na' ⇒ ssa_map_ok na' ssa -/
theorem ssa_map_ok_more (na na' : Nat) (ssa : HOL.num_map Nat) : ssa_map_ok na ssa ∧ na ≤ na' → ssa_map_ok na' ssa := by
  rintro ⟨h, hle⟩ x y hy
  exact ⟨(h x y hy).1, Nat.lt_of_lt_of_le (h x y hy).2 hle⟩
/- HOL4: ∀ls a. get_var x cst = SOME y /\ ¬MEM x ls /\ LENGTH ls = LENGTH a ⇒ get_var x (set_vars ls a cst) = SOME y -/
theorem get_var_ignore {α C F : Type} (ls : List Nat) (a : List (word_loc α)) (x : Nat) (y : word_loc α) (cst : wordSem.state α C F) :
    get_var x cst = some y ∧ ¬ List.Mem x ls ∧ ls.length = a.length → get_var x (set_vars ls a cst) = some y := by
  rintro ⟨he, hn, _⟩
  change sptree.lookup x (sptree.alist_insert ls a cst.locals) = some y
  rw [Aux.M12PartA.lookup_alist_absent ls a _ x hn]
  exact he
/- HOL4: ∀na ssaL ssaR. is_alloc_var na ∧ ssa_map_ok na ssaL ⇒ let (moveL,moveR,na',ssaU) = fix_inconsistencies prio ssaL ssaR na in ∀stL cstL. ssa_locals_rel na ssaL stL.locals cstL.locals ⇒ let (resL,rcstL) = evaluate (moveL,cstL) in resL = NONE ∧ ssa_locals_rel na' ssaU stL.locals rcstL.locals ∧ word_state_eq_rel cstL rcstL -/
theorem _root_.Aux.M12PartA.state_rel_trans {α C F : Type}
    {s t u : wordSem.state α C F} (h : word_state_eq_rel s t)
    (h' : word_state_eq_rel t u) : word_state_eq_rel s u := by
  unfold word_state_eq_rel at *
  grind only

theorem _root_.Aux.M12PartA.evaluate_seq_none {α C F : Type}
    {p q : wordLang.prog} {s t u : wordSem.state α C F}
    (hp : evaluate (p,s) = (none,t)) (hq : evaluate (q,t) = (none,u))
    (hr : word_state_eq_rel s t) : evaluate (.Seq p q,s) = (none,u) := by
  have hc : t.clock = s.clock := by unfold word_state_eq_rel at hr; grind only
  have ht : t.termdep = s.termdep := by unfold word_state_eq_rel at hr; grind only
  rw [evaluate,hp]
  simpa only [fix_clock,← hc,← ht,Nat.min_self,ite_true] using hq

theorem fix_inconsistencies_correctL {α C F : Type} (na : Nat) (ssaL ssaR : HOL.num_map Nat) (prio : Option (Sum Unit Unit)) :
    is_alloc_var na ∧ ssa_map_ok na ssaL →
    let q := fix_inconsistencies prio ssaL ssaR na
    ∀ stL cstL : wordSem.state α C F, ssa_locals_rel na ssaL stL.locals cstL.locals →
      let e := evaluate (q.1,cstL)
      e.1 = none ∧ ssa_locals_rel q.2.2.1 q.2.2.2 stL.locals e.2.locals ∧ word_state_eq_rel cstL e.2 := by
  rintro ⟨ha,hm⟩
  dsimp only
  intro st cst hr
  let vars := (sptree.toAList (sptree.union ssaL ssaR)).map Prod.fst
  have hd : HOL.ALL_DISTINCT vars := (Aux.ALL_DISTINCT_iff _).mpr (Aux.M12PartA.keys_nodup _)
  have hf := merge_moves_frame vars na ssaL ssaR ha
  have hc := merge_moves_correctL vars na ssaL ssaR st cst (priority prio true) ⟨ha,hd,hm⟩ hr
  unfold fix_inconsistencies
  dsimp only
  generalize hq : merge_moves vars ssaL ssaR na = q at hf hc ⊢
  obtain ⟨lm,rm,n,sl,sr⟩ := q
  dsimp only at hf hc ⊢
  generalize he : evaluate (.Move (priority prio true) lm,cst) = e at hc
  obtain ⟨res,s1⟩ := e
  dsimp only at hc
  obtain ⟨rfl,_,_,hr1,hs1⟩ := hc
  have hj := fake_moves_correctL vars n sl sr st s1 prio ⟨hf.1,hd,hf.2.2.1 hm⟩ hr1
  generalize hqq : fake_moves prio vars sl sr n = qq at hj ⊢
  obtain ⟨lp,rp,nn,sll,srr⟩ := qq
  dsimp only at hj ⊢
  generalize he' : evaluate (lp,s1) = e' at hj
  obtain ⟨res',s2⟩ := e'
  dsimp only at hj
  obtain ⟨rfl,_,_,hr2,hs2⟩ := hj
  rw [Aux.M12PartA.evaluate_seq_none he he' hs1]
  exact ⟨rfl,hr2,Aux.M12PartA.state_rel_trans hs1 hs2⟩
/- HOL4: ∀na ssaL ssaR prio. is_alloc_var na ∧ ssa_map_ok na ssaR ⇒ let (moveL,moveR,na',ssaU) = fix_inconsistencies prio ssaL ssaR na in ∀stR cstR. ssa_locals_rel na ssaR stR.locals cstR.locals ⇒ let (resR,rcstR) = evaluate (moveR,cstR) in resR = NONE ∧ ssa_locals_rel na' ssaU stR.locals rcstR.locals ∧ word_state_eq_rel cstR rcstR -/
theorem fix_inconsistencies_correctR {α C F : Type} (na : Nat) (ssaL ssaR : HOL.num_map Nat) (prio : Option (Sum Unit Unit)) :
    is_alloc_var na ∧ ssa_map_ok na ssaR →
    let q := fix_inconsistencies prio ssaL ssaR na
    ∀ stR cstR : wordSem.state α C F, ssa_locals_rel na ssaR stR.locals cstR.locals →
      let e := evaluate (q.2.1,cstR)
      e.1 = none ∧ ssa_locals_rel q.2.2.1 q.2.2.2 stR.locals e.2.locals ∧ word_state_eq_rel cstR e.2 := by
  rintro ⟨ha,hm⟩
  dsimp only
  intro st cst hr
  let vars := (sptree.toAList (sptree.union ssaL ssaR)).map Prod.fst
  have hd : HOL.ALL_DISTINCT vars := (Aux.ALL_DISTINCT_iff _).mpr (Aux.M12PartA.keys_nodup _)
  have hf := merge_moves_frame vars na ssaL ssaR ha
  have hdom := merge_moves_frame2 vars na ssaL ssaR
  have hc := merge_moves_correctR vars na ssaL ssaR st cst (priority prio false) ⟨ha,hd,hm⟩ hr
  unfold fix_inconsistencies
  dsimp only
  generalize hq : merge_moves vars ssaL ssaR na = q at hf hc hdom ⊢
  obtain ⟨lm,rm,n,sl,sr⟩ := q
  dsimp only at hf hc hdom ⊢
  have hcover : ∀ k, List.Mem k vars ↔ sptree.domain sl k ∨ sptree.domain sr k := by
    intro k
    rw [hdom.1,hdom.2.1]
    change List.Mem k vars ↔ HOL.UNION (sptree.domain ssaL) (sptree.domain ssaR) k
    rw [← Aux.M12PartA.domain_union]
    rw [← Aux.M12PartA.keys_domain (sptree.union ssaL ssaR)]
    rfl
  generalize he : evaluate (.Move (priority prio false) rm,cst) = e at hc
  obtain ⟨res,s1⟩ := e
  dsimp only at hc
  obtain ⟨rfl,_,_,hr1,hs1⟩ := hc
  have hj := fake_moves_correctR vars n sl sr st s1 prio ⟨hf.1,hd,hf.2.2.2 hm⟩ hr1
  have hfdom := fake_moves_frame2 vars n sl sr prio
  have hframe := fake_moves_frame3 vars n sl sr prio
  generalize hqq : fake_moves prio vars sl sr n = qq at hj hfdom hframe ⊢
  obtain ⟨lp,rp,nn,sll,srr⟩ := qq
  dsimp only at hj hfdom hframe ⊢
  have heq : ∀ k, sptree.lookup k sll = sptree.lookup k srr := by
    intro k
    by_cases hk : List.Mem k vars
    · by_cases hcommon : sptree.domain (sptree.inter sl sr) k
      · obtain ⟨hL,hR⟩ := hframe k (Or.inr hcommon)
        rw [hL,hR]
        apply hdom.2.2 k ⟨hk,?_⟩
        simpa only [Aux.M12PartA.domain_inter,hdom.1,hdom.2.1] using hcommon
      · exact hfdom.2.2 k ⟨hk,hcommon⟩
    · obtain ⟨hL,hR⟩ := hframe k (Or.inl hk)
      rw [hL,hR]
      have hne : ¬ (sptree.domain sl k ∨ sptree.domain sr k) := fun h => hk ((hcover k).mpr h)
      have hl : sptree.lookup k sl = none := by
        cases hl : sptree.lookup k sl with
        | none => rfl
        | some v => exact False.elim (hne (Or.inl ((Aux.domain_iff _ _).mpr ⟨v,hl⟩)))
      have hr : sptree.lookup k sr = none := by
        cases hr : sptree.lookup k sr with
        | none => rfl
        | some v => exact False.elim (hne (Or.inr ((Aux.domain_iff _ _).mpr ⟨v,hr⟩)))
      rw [hl,hr]
  have hdeq : sptree.domain sll = sptree.domain srr := by
    funext k
    apply propext
    simp only [Aux.domain_iff,heq k]
  generalize he' : evaluate (rp,s1) = e' at hj
  obtain ⟨res',s2⟩ := e'
  dsimp only at hj
  obtain ⟨rfl,_,_,hr2,hs2⟩ := hj
  rw [Aux.M12PartA.evaluate_seq_none he he' hs1]
  exact ⟨rfl,ssa_eq_rel_swap nn sll srr st s2 ⟨hr2,hdeq,heq⟩,
    Aux.M12PartA.state_rel_trans hs1 hs2⟩
/- HOL4: ∀st ssa na ls cst. ssa_locals_rel na ssa st.locals cst.locals ∧ set ls ⊆ domain st.locals ∧ ALL_DISTINCT ls ∧ ssa_map_ok na ssa ∧ word_state_eq_rel st cst ⇒ let (mov,ssa',na') = list_next_var_rename_move ssa na ls in let (res,rcst) = evaluate (mov,cst) in res = NONE ∧ ssa_locals_rel na' ssa' st.locals rcst.locals ∧ word_state_eq_rel st rcst ∧ (¬is_phy_var na ⇒ ∀w. is_phy_var w ⇒ lookup w rcst.locals = lookup w cst.locals) ∧ (∀x y. lookup x st.locals = SOME y ⇒ lookup (THE (lookup x ssa)) rcst.locals = SOME y) -/
theorem _root_.Aux.M12PartA.rename_move_preserve {α C F : Type}
    (src : HOL.num_map (word_loc α)) (ssa : HOL.num_map Nat) (na : Nat)
    (ls : List Nat) (cst : wordSem.state α C F)
    (hr : ssa_locals_rel na ssa src cst.locals)
    (hsub : HOL.SUBSET (HOL.LIST_TO_SET ls) (sptree.domain ssa))
    (hd : HOL.ALL_DISTINCT ls) (hm : ssa_map_ok na ssa) :
    let q := list_next_var_rename_move ssa na ls
    let e := evaluate (q.1,cst)
    e.1 = none ∧ ssa_locals_rel q.2.2 q.2.1 src e.2.locals ∧ word_state_eq_rel cst e.2 ∧
      (¬ is_phy_var na → ∀ w, is_phy_var w → sptree.lookup w e.2.locals = sptree.lookup w cst.locals) ∧
      (∀ x y, sptree.lookup x src = some y →
        (sptree.lookup x ssa).bind (fun z => sptree.lookup z e.2.locals) = some y) := by
  generalize hq : list_next_var_rename ls ssa na = q
  obtain ⟨ys,ss,nn⟩ := q
  have hshape := list_next_var_rename_lemma_1 ls ssa na ys ss nn hq
  have hmaps := list_next_var_rename_lemma_2' ls ssa na ys ss nn hq hd
  let old := option_lookup ssa
  let new := option_lookup ss
  let moves := ls.map (fun x => (new x,old x))
  have hdest : moves.map Prod.fst = ys := by
    simpa only [moves,List.map_map,Function.comp_def,new,option_lookup] using hmaps.1.symm
  have hsource : moves.map Prod.snd = ls.map old := by simp only [moves,List.map_map]; rfl
  have hzip : List.zip ys (ls.map old) = moves := by
    rw [hmaps.1]
    exact Aux.M12PartA.zip_maps ls new old
  have hds : (moves.map Prod.fst).Nodup := hdest ▸ (Aux.ALL_DISTINCT_iff _).mp hshape.1
  have hsrc : HOL.SUBSET (HOL.LIST_TO_SET (ls.map old)) (sptree.domain cst.locals) := by
    intro k hk
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hk
    obtain ⟨v,hv⟩ := (Aux.domain_iff _ _).mp (hsub x hx)
    simpa only [old,option_lookup,hv,Option.getD_some] using hr.1 x v hv
  obtain ⟨vals,hread,hvals⟩ := get_vars_eq (ls.map old) cst hsrc
  have hvm : vals = moves.map (fun p => (sptree.lookup p.2 cst.locals).getD (HOL.ARB : word_loc α)) := by
    rw [← hsource,List.map_map] at hvals
    exact hvals
  have heval : evaluate ((list_next_var_rename_move ssa na ls).1,cst) =
      (none,set_vars ys vals cst) := by
    simp only [list_next_var_rename_move,hq]
    change evaluate (.Move 0 (List.zip ys (ls.map old)),cst) = _
    rw [hzip,evaluate,if_pos ((Aux.ALL_DISTINCT_iff _).mpr hds),hsource,hread,hdest]
  have hkeep : ∀ k, k < na → sptree.lookup k (sptree.alist_insert ys vals cst.locals) = sptree.lookup k cst.locals := by
    intro k hk
    apply Aux.M12PartA.lookup_alist_absent
    intro hy
    rw [hshape.2.1] at hy
    obtain ⟨i,_,hi⟩ := List.mem_map.mp hy
    omega
  have hcopy : ∀ x ∈ ls, sptree.lookup (new x) (sptree.alist_insert ys vals cst.locals) = sptree.lookup (old x) cst.locals := by
    intro x hx
    obtain ⟨r,hxr⟩ := (Aux.domain_iff _ _).mp (hsub x hx)
    obtain ⟨v,hv⟩ := (Aux.domain_iff _ _).mp (hr.1 x r hxr)
    have hro : old x = r := by simp only [old,option_lookup,hxr,Option.getD_some]
    rw [← hdest,hvm]
    have hc := Aux.M12PartA.copy_lookup moves cst.locals cst.locals
      (HOL.ARB : word_loc α) hds (new x) (old x) (List.mem_map.mpr ⟨x,hx,rfl⟩)
    simpa only [hro,hv,Option.getD_some] using hc
  have hrel : ssa_locals_rel nn ss src (sptree.alist_insert ys vals cst.locals) := by
    constructor
    · intro x y hxy
      by_cases hx : List.Mem x ls
      · obtain ⟨r,hxr⟩ := (Aux.domain_iff _ _).mp (hsub x hx)
        obtain ⟨v,hv⟩ := (Aux.domain_iff _ _).mp (hr.1 x r hxr)
        have hro : old x = r := by simp only [old,option_lookup,hxr,Option.getD_some]
        have hry : new x = y := by simp only [new,option_lookup,hxy,Option.getD_some]
        exact (Aux.domain_iff _ _).mpr ⟨v,by simpa only [hry,hro,hv] using hcopy x hx⟩
      · rw [hmaps.2.2.1 x hx] at hxy
        obtain ⟨v,hv⟩ := (Aux.domain_iff _ _).mp (hr.1 x y hxy)
        exact (Aux.domain_iff _ _).mpr ⟨v,by rw [hkeep y (hm x y hxy).2]; exact hv⟩
    · intro x v hv
      obtain ⟨hx,hb,hlt⟩ := hr.2 x v hv
      obtain ⟨r,hxr⟩ := (Aux.domain_iff _ _).mp hx
      have hvo : sptree.lookup (old x) cst.locals = some v := by
        simpa only [old,option_lookup,hxr,Option.getD_some,Option.bind_some] using hb
      have hdss : sptree.domain ss x := hmaps.2.1 ▸ Or.inl hx
      obtain ⟨z,hxz⟩ := (Aux.domain_iff _ _).mp hdss
      refine ⟨hdss,?_,fun ha => by have := hlt ha; rw [hshape.2.2]; omega⟩
      have hnval : sptree.lookup (new x) (sptree.alist_insert ys vals cst.locals) = some v := by
        by_cases hxl : List.Mem x ls
        · exact (hcopy x hxl).trans hvo
        · have hlook := hmaps.2.2.1 x hxl
          have hnew : new x = r := by simp only [new,option_lookup,hlook,hxr,Option.getD_some]
          rw [hnew,hkeep r (hm x r hxr).2]
          simpa only [old,option_lookup,hxr,Option.getD_some] using hvo
      simpa only [new,option_lookup,hxz,Option.bind_some,Option.getD_some] using hnval
  have hphy : ¬ is_phy_var na → ∀ w, is_phy_var w →
      sptree.lookup w (sptree.alist_insert ys vals cst.locals) = sptree.lookup w cst.locals := by
    intro hn w hw
    apply Aux.M12PartA.lookup_alist_absent
    intro hy
    rw [hshape.2.1] at hy
    obtain ⟨i,_,hi⟩ := List.mem_map.mp hy
    unfold is_phy_var at hn hw
    omega
  have hold : ∀ x v, sptree.lookup x src = some v →
      (sptree.lookup x ssa).bind (fun z => sptree.lookup z (sptree.alist_insert ys vals cst.locals)) = some v := by
    intro x v hv
    obtain ⟨hx,hb,_⟩ := hr.2 x v hv
    obtain ⟨r,hxr⟩ := (Aux.domain_iff _ _).mp hx
    simpa only [hxr,Option.bind_some,hkeep r (hm x r hxr).2] using hb
  dsimp only
  rw [heval]
  simp only [list_next_var_rename_move,hq,set_vars]
  exact ⟨True.intro,hrel,by simp [word_state_eq_rel],hphy,hold⟩

theorem list_next_var_rename_move_preserve {α C F : Type} : ∀ (st : wordSem.state α C F) (ssa : HOL.num_map Nat) (na : Nat) (ls : List Nat) (cst : wordSem.state α C F),
  ssa_locals_rel na ssa st.locals cst.locals ∧ HOL.SUBSET (HOL.LIST_TO_SET ls) (sptree.domain st.locals) ∧ HOL.ALL_DISTINCT ls ∧ ssa_map_ok na ssa ∧ word_state_eq_rel st cst →
  let q := list_next_var_rename_move ssa na ls; let e := evaluate (q.1,cst)
  e.1 = none ∧ ssa_locals_rel q.2.2 q.2.1 st.locals e.2.locals ∧ word_state_eq_rel st e.2 ∧
  (¬ is_phy_var na → ∀ w, is_phy_var w → sptree.lookup w e.2.locals = sptree.lookup w cst.locals) ∧
  (∀ x y, sptree.lookup x st.locals = some y → (sptree.lookup x ssa).bind (fun z => sptree.lookup z e.2.locals) = some y) := by
  rintro st ssa na ls cst ⟨hr,hsub,hd,hm,hs⟩
  have hsub' : HOL.SUBSET (HOL.LIST_TO_SET ls) (sptree.domain ssa) := by
    intro x hx
    obtain ⟨v,hv⟩ := (Aux.domain_iff _ _).mp (hsub x hx)
    exact (hr.2 x v hv).1
  have h := Aux.M12PartA.rename_move_preserve st.locals ssa na ls cst hr hsub' hd hm
  exact ⟨h.1,h.2.1,Aux.M12PartA.state_rel_trans hs h.2.2.1,h.2.2.2⟩
/- HOL4: ∀ssa cst_locs ls. (∀x y. lookup x ssa = SOME y ⇒ y IN domain cst_locs) /\ set ls SUBSET domain ssa ⇒ set (MAP (option_lookup ssa) ls) SUBSET domain cst_locs -/
theorem option_lookup_subset_helper {α : Type} (ssa : HOL.num_map Nat) (cst_locs : HOL.num_map α) (ls : List Nat) :
  (∀ x y, sptree.lookup x ssa = some y → sptree.domain cst_locs y) ∧ HOL.SUBSET (HOL.LIST_TO_SET ls) (sptree.domain ssa) → HOL.SUBSET (HOL.LIST_TO_SET (List.map (option_lookup ssa) ls)) (sptree.domain cst_locs) := by
  rintro ⟨hr, hs⟩ n hn
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hn
  obtain ⟨y, hy⟩ := (Aux.mem_domain _ _).mp (hs x hx)
  simpa [option_lookup, hy] using hr x y hy
/- HOL4: ∀(st:('a,'b,'c) wordSem$state) ssa na ls cst. ssa_locals_rel na ssa st.locals cst.locals ∧ set ls ⊆ domain ssa ∧ ALL_DISTINCT ls ∧ ssa_map_ok na ssa ∧ word_state_eq_rel st cst ⇒ let (mov,ssa',na') = list_next_var_rename_move ssa na ls in let (res,rcst) = evaluate (mov,cst) in res = NONE ∧ ssa_locals_rel na' ssa' st.locals rcst.locals ∧ word_state_eq_rel st rcst -/
theorem list_next_var_rename_move_preserve_weak {α C F : Type} : ∀ (st : wordSem.state α C F) (ssa : HOL.num_map Nat) (na : Nat) (ls : List Nat) (cst : wordSem.state α C F),
  ssa_locals_rel na ssa st.locals cst.locals ∧ HOL.SUBSET (HOL.LIST_TO_SET ls) (sptree.domain ssa) ∧ HOL.ALL_DISTINCT ls ∧ ssa_map_ok na ssa ∧ word_state_eq_rel st cst →
  let q := list_next_var_rename_move ssa na ls; let e := evaluate (q.1,cst)
  e.1 = none ∧ ssa_locals_rel q.2.2 q.2.1 st.locals e.2.locals ∧ word_state_eq_rel st e.2 := by
  rintro st ssa na ls cst ⟨hr,hsub,hd,hm,hs⟩
  have h := Aux.M12PartA.rename_move_preserve st.locals ssa na ls cst hr hsub hd hm
  exact ⟨h.1,h.2.1,Aux.M12PartA.state_rel_trans hs h.2.2.1⟩
/- HOL4: ∀ls x locs a b. LENGTH ls = LENGTH x /\ ALL_DISTINCT ls /\ LENGTH a = LENGTH b /\ (∀e. MEM e ls ⇒ ¬MEM e a) ⇒ get_vars ls (st with locals := alist_insert (a++ls) (b++x) locs) = SOME x -/
theorem get_vars_list_insert_eq_gen {α C F : Type} (ls : List Nat) (x : List (word_loc α)) (locs : HOL.num_map (word_loc α)) (a : List Nat) (b : List (word_loc α)) (st : wordSem.state α C F) :
  ls.length = x.length ∧ HOL.ALL_DISTINCT ls ∧ a.length = b.length ∧ (∀ e, List.Mem e ls → ¬ List.Mem e a) → get_vars ls {st with locals := sptree.alist_insert (a ++ ls) (b ++ x) locs} = some x := by
  rintro ⟨hl, hd, hab, hdis⟩
  apply Aux.M12PartA.read_alist ls x _ locs ((Aux.ALL_DISTINCT_iff _).mp hd) hl
  intro k hk
  exact Aux.M12PartA.lookup_alist_prefix a b ls x locs k hab (fun hm => hdis k ((Aux.M12PartA.raw_mem_iff _ _).mpr hk) ((Aux.M12PartA.raw_mem_iff _ _).mpr hm))
/- HOL4: ∀ls x. ALL_DISTINCT ls /\ LENGTH x = LENGTH ls ⇒ get_vars ls (set_vars ls x cst) = SOME x -/
theorem get_vars_set_vars_eq {α C F : Type} (ls : List Nat) (x : List (word_loc α)) (cst : wordSem.state α C F) : HOL.ALL_DISTINCT ls ∧ x.length = ls.length → get_vars ls (set_vars ls x cst) = some x := by
  rintro ⟨hd, hl⟩
  apply Aux.M12PartA.read_alist ls x (set_vars ls x cst) cst.locals ((Aux.ALL_DISTINCT_iff _).mp hd) hl.symm
  intros
  rfl
/- HOL4: ssa_map_ok na ssa /\ ssa_locals_rel na ssa st.locals cst.locals /\ is_phy_var v ⇒ ssa_locals_rel na ssa st.locals (set_var v a cst).locals -/
theorem ssa_locals_rel_ignore_set_var {α C F : Type} (na : Nat) (ssa : HOL.num_map Nat) (st : wordSem.state α C F) (cst : wordSem.state α C' F') (v : Nat) (a : word_loc α) :
  ssa_map_ok na ssa ∧ ssa_locals_rel na ssa st.locals cst.locals ∧ is_phy_var v → ssa_locals_rel na ssa st.locals (set_var v a cst).locals := by
  rintro ⟨hm, hr, hv⟩
  apply Aux.M12PartA.ssa_target_congr hr
  intro x y hy
  have hne : y ≠ v := fun he => (hm x y hy).1 (he ▸ hv)
  exact Aux.lookup_insert_ne a y v cst.locals hne
/- HOL4: ssa_map_ok na ssa /\ ssa_locals_rel na ssa stloc cstloc /\ is_phy_var v ⇒ ssa_locals_rel na ssa stloc (insert v a cstloc) -/
theorem ssa_locals_rel_ignore_insert {α : Type} (na : Nat) (ssa : HOL.num_map Nat) (stloc cstloc : HOL.num_map α) (v : Nat) (a : α) :
  ssa_map_ok na ssa ∧ ssa_locals_rel na ssa stloc cstloc ∧ is_phy_var v → ssa_locals_rel na ssa stloc (sptree.insert v a cstloc) := by
  rintro ⟨hm, hr, hv⟩
  apply Aux.M12PartA.ssa_target_congr hr
  intro x y hy
  have hne : y ≠ v := fun he => (hm x y hy).1 (he ▸ hv)
  exact Aux.lookup_insert_ne a y v cstloc hne
/- HOL4: ssa_map_ok na ssa /\ ssa_locals_rel na ssa st.locals cst.locals /\ EVERY is_phy_var ls /\ LENGTH ls = LENGTH x ⇒ ssa_locals_rel na ssa st.locals (alist_insert ls x cst.locals) -/
theorem ssa_locals_rel_ignore_list_insert {α C F : Type} (na : Nat) (ssa : HOL.num_map Nat) (st : wordSem.state α C F) (cst : wordSem.state α C' F') (ls : List Nat) (x : List (word_loc α)) :
  ssa_map_ok na ssa ∧ ssa_locals_rel na ssa st.locals cst.locals ∧ HOL.EVERY is_phy_var ls ∧ ls.length = x.length → ssa_locals_rel na ssa st.locals (sptree.alist_insert ls x cst.locals) := by
  rintro ⟨hm, hr, hp, _⟩
  apply Aux.M12PartA.ssa_target_congr hr
  intro n y hy
  apply Aux.M12PartA.lookup_alist_absent
  intro hmem
  exact (hm n y hy).1 ((Aux.EVERY_iff _ _).mp hp y hmem)
/- HOL4: ssa_locals_rel na ssa stl cstl /\ ssa_map_ok na ssa /\ n < na ⇒ ssa_locals_rel (na+4) (insert n na ssa) (insert n w stl) (insert na w cstl) -/
theorem ssa_locals_rel_set_var {α : Type} (na n : Nat) (ssa : HOL.num_map Nat) (stl cstl : HOL.num_map α) (w : α) :
  ssa_locals_rel na ssa stl cstl ∧ ssa_map_ok na ssa ∧ n < na → ssa_locals_rel (na + 4) (sptree.insert n na ssa) (sptree.insert n w stl) (sptree.insert na w cstl) := by
  rintro ⟨hr, hm, hn⟩
  constructor
  · intro x y hy
    rw [Aux.lookup_insert] at hy
    split at hy
    · cases hy
      exact (Aux.mem_domain _ _).mpr ⟨w, Aux.lookup_insert_same _ _ _⟩
    · obtain ⟨v, hv⟩ := (Aux.mem_domain _ _).mp (hr.1 x y hy)
      have hne : y ≠ na := by have := (hm x y hy).2; omega
      exact (Aux.mem_domain _ _).mpr ⟨v, by simpa [Aux.lookup_insert, hne] using hv⟩
  · intro x y hy
    rw [Aux.lookup_insert] at hy
    by_cases he : x = n
    · subst x
      simp only [↓reduceIte, Option.some.injEq] at hy
      subst y
      refine ⟨(Aux.mem_domain _ _).mpr ⟨na, Aux.lookup_insert_same _ _ _⟩, ?_, fun _ => by omega⟩
      simp [Aux.lookup_insert]
    · rw [if_neg he] at hy
      obtain ⟨hd, hb, hp⟩ := hr.2 x y hy
      obtain ⟨v, hv⟩ := (Aux.mem_domain _ _).mp hd
      have hne : v ≠ na := by have := (hm x v hv).2; omega
      refine ⟨(Aux.mem_domain _ _).mpr ⟨v, by simp [Aux.lookup_insert, he, hv]⟩, ?_, fun h => by have := hp h; omega⟩
      simpa [Aux.lookup_insert, he, hv, hne] using hb
/- HOL4: ssa_locals_rel na ssa stloc cstloc /\ ssa_map_ok na ssa /\ n < na ⇒ ssa_locals_rel (na+4) (insert n na ssa) (insert n w stloc) (insert na w cstloc) -/
theorem ssa_locals_rel_insert {α : Type} (na n : Nat) (ssa : HOL.num_map Nat) (stloc cstloc : HOL.num_map α) (w : α) :
  ssa_locals_rel na ssa stloc cstloc ∧ ssa_map_ok na ssa ∧ n < na → ssa_locals_rel (na + 4) (sptree.insert n na ssa) (sptree.insert n w stloc) (sptree.insert na w cstloc) := by
  exact ssa_locals_rel_set_var na n ssa stloc cstloc w
theorem _root_.Aux.M12PartA.ssa_locals_congr {α : Type} {na : Nat}
    {ssa : HOL.num_map Nat} {s t s' t' : HOL.num_map α}
    (h : ssa_locals_rel na ssa s t)
    (hs : ∀ n, sptree.lookup n s' = sptree.lookup n s)
    (ht : ∀ n, sptree.lookup n t' = sptree.lookup n t) :
    ssa_locals_rel na ssa s' t' := by
  constructor
  · intro x y hy
    obtain ⟨v,hv⟩ := (Aux.domain_iff _ _).mp (h.1 x y hy)
    exact (Aux.domain_iff _ _).mpr ⟨v,by rw [ht]; exact hv⟩
  · intro x y hy
    rw [hs] at hy
    obtain ⟨hd,hb,hlt⟩ := h.2 x y hy
    refine ⟨hd,?_,hlt⟩
    simpa only [show (fun z => sptree.lookup z t') = (fun z => sptree.lookup z t) from funext ht] using hb

theorem _root_.Aux.M12PartA.alist_insert_comm_lookup {α : Type}
    (ns : List Nat) (vs : List α) (n : Nat) (v : α) (t : HOL.num_map α)
    (hn : n ∉ ns) (k : Nat) :
    sptree.lookup k (sptree.alist_insert ns vs (sptree.insert n v t)) =
      sptree.lookup k (sptree.insert n v (sptree.alist_insert ns vs t)) := by
  induction ns generalizing vs with
  | nil => rfl
  | cons a ns ih =>
      cases vs with
      | nil => rfl
      | cons w vs =>
          simp only [sptree.alist_insert,Aux.lookup_insert]
          by_cases hka : k = a
          · have hkn : k ≠ n := by intro he; exact hn (by simp [← he,hka])
            simp only [if_pos hka,if_neg hkn]
          · simp only [if_neg hka]
            simpa only [Aux.lookup_insert,if_neg hka] using
              ih vs (fun hm => hn (by simp [hm]))
/- HOL4: list_next_var_rename xs ssa na = (ys,ssa',na') /\ ssa_locals_rel na ssa stloc cstloc /\ ssa_map_ok na ssa /\ LENGTH xs = LENGTH ls /\ EVERY (λx. x < na) xs /\ ALL_DISTINCT xs /\ ¬is_phy_var na ⇒ ssa_locals_rel na' ssa' (alist_insert xs ls stloc) (alist_insert ys ls cstloc) -/
theorem ssa_locals_rel_list_next_var_rename {α : Type} (xs : List Nat) (ssa : HOL.num_map Nat) (na : Nat) (stloc cstloc : HOL.num_map α) (ys : List Nat) (ssa' : HOL.num_map Nat) (na' : Nat) (vals : List α) :
  list_next_var_rename xs ssa na = (ys,ssa',na') ∧ ssa_locals_rel na ssa stloc cstloc ∧ ssa_map_ok na ssa ∧ xs.length = vals.length ∧ HOL.EVERY (fun x => x < na) xs ∧ HOL.ALL_DISTINCT xs ∧ ¬ is_phy_var na → ssa_locals_rel na' ssa' (sptree.alist_insert xs vals stloc) (sptree.alist_insert ys vals cstloc) := by
  induction xs generalizing ssa na stloc cstloc ys ssa' na' vals with
  | nil =>
      rintro ⟨he,hr,_,hl,_⟩
      cases vals <;> simp only [List.length_nil,List.length_cons] at hl
      · cases he; exact hr
      · omega
  | cons x xs ih =>
      rintro ⟨he,hr,hm,hl,hlt,hd,hn⟩
      cases vals with
      | nil => simp at hl
      | cons w vals =>
          obtain ⟨hx,hlt⟩ := hlt
          obtain ⟨hxn,hd⟩ := List.nodup_cons.mp ((Aux.ALL_DISTINCT_iff _).mp hd)
          have hr' := ssa_locals_rel_set_var na x ssa stloc cstloc w ⟨hr,hm,hx⟩
          have hm' := ssa_map_ok_extend na x ssa ⟨hm,hn⟩
          have hn' : ¬ is_phy_var (na+4) := by unfold is_phy_var at *; omega
          generalize hq : list_next_var_rename xs (sptree.insert x na ssa) (na+4) = q
          obtain ⟨zs,ss,nn⟩ := q
          have hi := ih (sptree.insert x na ssa) (na+4) (sptree.insert x w stloc)
            (sptree.insert na w cstloc) zs ss nn vals
            ⟨hq,hr',hm',by simpa using hl,by
              rw [Aux.EVERY_iff] at hlt ⊢
              intro a ha
              have := hlt a ha
              omega,(Aux.ALL_DISTINCT_iff _).mpr hd,hn'⟩
          have hna : na ∉ zs := by
            intro ha
            have hh := (list_next_var_rename_lemma_1 xs _ (na+4) zs ss nn hq).2.1
            rw [hh] at ha
            obtain ⟨j,_,hj⟩ := List.mem_map.mp ha
            omega
          simp only [list_next_var_rename,next_var_rename,hq] at he
          cases he
          apply Aux.M12PartA.ssa_locals_congr hi
          · intro k
            exact (Aux.M12PartA.alist_insert_comm_lookup xs vals x w stloc hxn k).symm
          · intro k
            exact (Aux.M12PartA.alist_insert_comm_lookup zs vals na w cstloc hna k).symm
/- HOL4: is_alloc_var na ⇒ is_alloc_var (na+4) -/
theorem is_alloc_var_add (na : Nat) : is_alloc_var na → is_alloc_var (na + 4) := by
  unfold is_alloc_var
  omega
/- HOL4: is_stack_var na ⇒ is_stack_var (na+4) -/
theorem is_stack_var_add (na : Nat) : is_stack_var na → is_stack_var (na + 4) := by
  unfold is_stack_var
  omega
/- HOL4: is_alloc_var na ⇒ is_stack_var (na+2) -/
theorem is_alloc_var_flip (na : Nat) : is_alloc_var na → is_stack_var (na + 2) := by
  unfold is_alloc_var is_stack_var
  omega
/- HOL4: is_stack_var na ⇒ is_alloc_var (na+2) -/
theorem is_stack_var_flip (na : Nat) : is_stack_var na → is_alloc_var (na + 2) := by
  unfold is_alloc_var is_stack_var
  omega
/- HOL4: list_next_var_rename ls ssa na = (ls',ssa',na') ==> (is_alloc_var na \/ is_stack_var na) /\ ssa_map_ok na ssa ⇒ na ≤ na' /\ (is_alloc_var na ⇒ is_alloc_var na') /\ (is_stack_var na ⇒ is_stack_var na') /\ ssa_map_ok na' ssa' -/
theorem list_next_var_rename_props (ls : List Nat) (ssa : HOL.num_map Nat) (na : Nat) (ls' : List Nat) (ssa' : HOL.num_map Nat) (na' : Nat) :
  list_next_var_rename ls ssa na = (ls',ssa',na') → (is_alloc_var na ∨ is_stack_var na) ∧ ssa_map_ok na ssa → na ≤ na' ∧ (is_alloc_var na → is_alloc_var na') ∧ (is_stack_var na → is_stack_var na') ∧ ssa_map_ok na' ssa' := by
  induction ls generalizing ssa na ls' ssa' na' with
  | nil =>
      intro he h
      cases he
      exact ⟨Nat.le_refl _, id, id, h.2⟩
  | cons a ls ih =>
      intro he h
      generalize hq : list_next_var_rename ls (sptree.insert a na ssa) (na + 4) = q
      obtain ⟨ys, ss, nn⟩ := q
      have hn : ¬ is_phy_var na := by rcases h.1 with h | h <;> unfold is_alloc_var is_stack_var is_phy_var at * <;> omega
      have hm := ssa_map_ok_extend na a ssa ⟨h.2, hn⟩
      have hp : is_alloc_var (na + 4) ∨ is_stack_var (na + 4) := h.1.elim (fun ha => Or.inl (is_alloc_var_add na ha)) (fun hs => Or.inr (is_stack_var_add na hs))
      have hi := ih (sptree.insert a na ssa) (na + 4) ys ss nn hq ⟨hp, hm⟩
      simp only [list_next_var_rename, next_var_rename, hq] at he
      cases he
      exact ⟨by omega, fun ha => hi.2.1 (is_alloc_var_add na ha), fun hs => hi.2.2.1 (is_stack_var_add na hs), hi.2.2.2⟩
/- HOL4: list_next_var_rename_move ssa na ls = (ls',ssa',na') ==> (is_alloc_var na \/ is_stack_var na) /\ ssa_map_ok na ssa ⇒ na ≤ na' /\ ... -/
theorem list_next_var_rename_move_props (ls : List Nat) (ssa : HOL.num_map Nat) (na : Nat) (ls' : wordLang.prog) (ssa' : HOL.num_map Nat) (na' : Nat) :
  list_next_var_rename_move ssa na ls = (ls',ssa',na') → (is_alloc_var na ∨ is_stack_var na) ∧ ssa_map_ok na ssa → na ≤ na' ∧ (is_alloc_var na → is_alloc_var na') ∧ (is_stack_var na → is_stack_var na') ∧ ssa_map_ok na' ssa' := by
  intro he h
  generalize hq : list_next_var_rename ls ssa na = q at he
  obtain ⟨ys, ss, nn⟩ := q
  simp only [list_next_var_rename_move, hq] at he
  have hi := list_next_var_rename_props ls ssa na ys ss nn hq h
  cases he
  exact hi
/- HOL4: next_var_rename ls ssa na = (ls',ssa',na') ==> (is_alloc_var na \/ is_stack_var na) /\ ssa_map_ok na ssa ⇒ na ≤ na' /\ ... -/
theorem next_var_rename_props (ls : Nat) (ssa : HOL.num_map Nat) (na : Nat) (ls' : Nat) (ssa' : HOL.num_map Nat) (na' : Nat) :
  next_var_rename ls ssa na = (ls',ssa',na') → (is_alloc_var na ∨ is_stack_var na) ∧ ssa_map_ok na ssa → na ≤ na' ∧ (is_alloc_var na → is_alloc_var na') ∧ (is_stack_var na → is_stack_var na') ∧ ssa_map_ok na' ssa' := by
  intro he h
  cases he
  refine ⟨by omega, is_alloc_var_add na, is_stack_var_add na, ssa_map_ok_extend na ls ssa ⟨h.2, ?_⟩⟩
  rcases h.1 with h | h <;> unfold is_alloc_var is_stack_var is_phy_var at * <;> omega
/- HOL4: ∀bits i ssa na i' ssa' na'. ssa_cc_trans_inst bits i ssa na = (i',ssa',na') ==> ssa_map_ok na ssa /\ is_alloc_var na ⇒ na ≤ na' /\ is_alloc_var na' /\ ssa_map_ok na' ssa' -/
theorem ssa_cc_trans_inst_props (bits : Nat) (i : asm.inst) (i' : wordLang.prog) (ssa ssa' : HOL.num_map Nat) (na na' : Nat) :
  ssa_cc_trans_inst bits i ssa na = (i',ssa',na') → ssa_map_ok na ssa ∧ is_alloc_var na → na ≤ na' ∧ is_alloc_var na' ∧ ssa_map_ok na' ssa' := by
  intro he ⟨hm,ha⟩
  have hn : ¬ is_phy_var na := by unfold is_alloc_var at ha; unfold is_phy_var; omega
  have hn4 : ¬ is_phy_var (na + 4) := by unfold is_alloc_var at ha; unfold is_phy_var; omega
  have h1 := fun x => ssa_map_ok_extend na x ssa ⟨hm,hn⟩
  have h2 := fun x y => ssa_map_ok_extend (na+4) y (sptree.insert x na ssa) ⟨h1 x,hn4⟩
  cases i
  case' Arith ar =>
    cases ar
    case' Binop op r1 r2 ri => cases ri
    case' Shift sh r1 r2 ri => cases ri
  case' Mem m r a => cases m <;> cases a
  case' FP fp => cases fp
  all_goals
    simp only [ssa_cc_trans_inst,next_var_rename] at he
    try split at he
  all_goals try split at he
  all_goals
    cases he
    exact ⟨by omega,by first | exact ha | exact is_alloc_var_add na ha | exact is_alloc_var_add (na+4) (is_alloc_var_add na ha),by first | exact hm | exact h1 _ | exact h2 _ _⟩
/- HOL4: ∀ssaL ssaR na a b na' ssaU. fix_inconsistencies prio ssaL ssaR na = (a,b,na',ssaU) ==> is_alloc_var na /\ ssa_map_ok na ssaL /\ ssa_map_ok na ssaR ⇒ na ≤ na' /\ is_alloc_var na' /\ ssa_map_ok na' ssaU -/
theorem fix_inconsistencies_props (ssaL ssaR : HOL.num_map Nat) (na : Nat) (a b : wordLang.prog) (na' : Nat) (ssaU : HOL.num_map Nat) (prio : Option (Sum Unit Unit)) :
  fix_inconsistencies prio ssaL ssaR na = (a,b,na',ssaU) → is_alloc_var na ∧ ssa_map_ok na ssaL ∧ ssa_map_ok na ssaR → na ≤ na' ∧ is_alloc_var na' ∧ ssa_map_ok na' ssaU := by
  rintro he ⟨ha,hL,hR⟩
  unfold fix_inconsistencies at he
  dsimp only at he
  generalize hm : merge_moves _ ssaL ssaR na = m at he
  obtain ⟨lm,rm,n,sl,sr⟩ := m
  have hi := merge_moves_frame ((sptree.toAList (sptree.union ssaL ssaR)).map Prod.fst) na ssaL ssaR ha
  rw [hm] at hi
  dsimp only at hi
  generalize hq : fake_moves prio _ sl sr n = q at he
  obtain ⟨lp,rp,nn,sll,srr⟩ := q
  have hj := fake_moves_frame ((sptree.toAList (sptree.union ssaL ssaR)).map Prod.fst) n sl sr prio hi.1
  rw [hq] at hj
  dsimp only at hj
  cases he
  exact ⟨Nat.le_trans hi.2.1 hj.2.1,hj.1,hj.2.2.1 (hi.2.2.1 hL)⟩
/- HOL4: is_stack_var (na+2) = is_alloc_var na /\ is_alloc_var (na+2) = is_stack_var na -/
theorem flip_rw (na : Nat) : (is_stack_var (na + 2) ↔ is_alloc_var na) ∧ (is_alloc_var (na + 2) ↔ is_stack_var na) := by
  simp only [is_stack_var, is_alloc_var]
  omega
/- HOL4: ssa_map_ok na ssa ⇒ ssa_map_ok (na+2) ssa -/
theorem ssa_map_ok_lem (na : Nat) (ssa : HOL.num_map Nat) : ssa_map_ok na ssa → ssa_map_ok (na + 2) ssa := by
  intro h
  exact ssa_map_ok_more na (na + 2) ssa ⟨h, by omega⟩
/- HOL4: ∀ls ssa na ls' ssa' na'. list_next_var_rename_move ssa (na+2) ls = (ls',ssa',na') ==> ... -/
theorem list_next_var_rename_move_props_2 (ls : List Nat) (ssa : HOL.num_map Nat) (na : Nat) (ls' : wordLang.prog) (ssa' : HOL.num_map Nat) (na' : Nat) :
  list_next_var_rename_move ssa (na + 2) ls = (ls',ssa',na') → (is_alloc_var na ∨ is_stack_var na) ∧ ssa_map_ok na ssa → (na + 2) ≤ na' ∧ (is_alloc_var na → is_stack_var na') ∧ (is_stack_var na → is_alloc_var na') ∧ ssa_map_ok na' ssa' := by
  intro he h
  have hp : is_alloc_var (na + 2) ∨ is_stack_var (na + 2) := h.1.elim (fun ha => Or.inr ((flip_rw na).1.mpr ha)) (fun hs => Or.inl ((flip_rw na).2.mpr hs))
  have hi := list_next_var_rename_move_props ls ssa (na + 2) ls' ssa' na' he ⟨hp, ssa_map_ok_lem na ssa h.2⟩
  exact ⟨hi.1, fun ha => hi.2.2.1 ((flip_rw na).1.mpr ha), fun hs => hi.2.1 ((flip_rw na).2.mpr hs), hi.2.2.2⟩
/- HOL4: ssa_map_ok na ssa ⇒ ssa_map_ok na (inter ssa ssa') -/
theorem ssa_map_ok_inter {β : Type} (na : Nat) (ssa : HOL.num_map Nat) (ssa' : HOL.num_map β) : ssa_map_ok na ssa → ssa_map_ok na (sptree.inter ssa ssa') := by
  intro h x y hy
  rw [Aux.lookup_inter] at hy
  cases he : sptree.lookup x ssa' with
  | none => simp [he] at hy
  | some v => exact h x y (by simpa [he] using hy)
/- HOL4: ssa_map_ok na ssa /\ y < na /\ ¬is_phy_var y ⇒ ssa_map_ok na (insert x y ssa) -/
theorem ssa_map_ok_insert (na x y : Nat) (ssa : HOL.num_map Nat) : ssa_map_ok na ssa ∧ y < na ∧ ¬ is_phy_var y → ssa_map_ok na (sptree.insert x y ssa) := by
  rintro ⟨h, hy, hp⟩ a b hb
  rw [Aux.lookup_insert] at hb
  split at hb
  · cases hb; exact ⟨hp, hy⟩
  · exact h a b hb
/- HOL4: ∀ls ssa. ssa_map_ok na ssa /\ EVERY (λx. SND x < na /\ ¬is_phy_var (SND x)) ls ⇒ ssa_map_ok na (force_rename ls ssa) -/
theorem ssa_map_ok_force_rename (ls : List (Nat × Nat)) (ssa : HOL.num_map Nat) (na : Nat) : ssa_map_ok na ssa ∧ HOL.EVERY (fun x => x.2 < na ∧ ¬ is_phy_var x.2) ls → ssa_map_ok na (force_rename ls ssa) := by
  induction ls generalizing ssa with
  | nil => exact fun h => h.1
  | cons p ps ih =>
      rintro ⟨hm, hp, ht⟩
      exact ih _ ⟨ssa_map_ok_insert na p.1 p.2 ssa ⟨hm, hp⟩, ht⟩
theorem _root_.Aux.M12PartA.loop_bounds (names exits : HOL.num_map Unit)
    (ssa : HOL.num_map Nat) (na : Nat) (p : wordLang.prog)
    (ss : HOL.num_map Nat) (nn : Nat)
    (he : loop_setup names exits ssa na = (p,ss,nn))
    (hm : ssa_map_ok na ssa) (ha : is_alloc_var na) :
    na ≤ nn ∧ is_alloc_var nn ∧ ssa_map_ok nn ss := by
  unfold loop_setup at he
  dsimp only at he
  generalize hq : list_next_var_rename _ ssa na = q at he
  obtain ⟨ys,ss1,nn1⟩ := q
  have hi := list_next_var_rename_props _ ssa na ys ss1 nn1 hq ⟨Or.inl ha,hm⟩
  generalize hr : list_next_var_rename_move _ _ _ = r at he
  obtain ⟨p1,ss2,nn2⟩ := r
  have hj := list_next_var_rename_move_props _ ss1 nn1 p1 ss2 nn2 hr ⟨Or.inl (hi.2.1 ha),hi.2.2.2⟩
  cases he
  exact ⟨Nat.le_trans hi.1 hj.1,hj.2.1 (hi.2.1 ha),hj.2.2.2⟩

theorem _root_.Aux.M12PartA.zip_right {α β : Type} (xs : List α) (ys : List β)
    (p : α × β) (hp : p ∈ xs.zip ys) : p.2 ∈ ys := by
  induction xs generalizing ys with
  | nil => simp at hp
  | cons x xs ih =>
      cases ys with
      | nil => simp at hp
      | cons y ys =>
          rcases List.mem_cons.mp hp with rfl | ht
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem y (ih ys ht)

/- HOL4: ∀bits prog ssa na lt prog' ssa' na'. ssa_cc_trans bits prog ssa na lt = (prog',ssa',na') ==> ssa_map_ok na ssa /\ is_alloc_var na ⇒ na ≤ na' /\ is_alloc_var na' /\ ssa_map_ok na' ssa' -/
theorem ssa_cc_trans_props (bits : Nat) (prog : wordLang.prog) (ssa : HOL.num_map Nat) (na : Nat) (lt : List (HOL.num_map Nat × HOL.num_map Unit × HOL.num_map Unit)) (prog' : wordLang.prog) (ssa' : HOL.num_map Nat) (na' : Nat) :
  ssa_cc_trans bits prog ssa na lt = (prog',ssa',na') → ssa_map_ok na ssa ∧ is_alloc_var na → na ≤ na' ∧ is_alloc_var na' ∧ ssa_map_ok na' ssa' := by
  rintro he ⟨hm,ha⟩
  have hn : ¬ is_phy_var na := by unfold is_alloc_var at ha; unfold is_phy_var; omega
  have hnext (x : Nat) := ssa_map_ok_extend na x ssa ⟨hm,hn⟩
  cases prog with
  | Skip | Store _ _ | Raise _ | Return _ _ | Tick | Set _ _ | DataBufferWrite _ _ =>
      simp only [ssa_cc_trans] at he
      cases he
      exact ⟨Nat.le_refl _,ha,hm⟩
  | Assign n e | Get n s | OpCurrHeap b n src | LocValue n l | PtrEq n v1 v2 tw fw =>
      simp only [ssa_cc_trans,next_var_rename] at he
      cases he
      exact ⟨by omega,is_alloc_var_add na ha,hnext n⟩
  | StoreConsts a b c d ws =>
      simp only [ssa_cc_trans,next_var_rename] at he
      cases he
      exact ⟨by omega,is_alloc_var_add _ (is_alloc_var_add na ha),
        ssa_map_ok_extend _ c _ ⟨hnext d,by unfold is_phy_var is_alloc_var at *; omega⟩⟩
  | Inst i => exact ssa_cc_trans_inst_props bits i prog' ssa ssa' na na' he ⟨hm,ha⟩
  | Move pri ls =>
      simp only [ssa_cc_trans] at he
      generalize hq : list_next_var_rename (ls.map Prod.fst) ssa na = q at he
      obtain ⟨ys,ss,nn⟩ := q
      have hi := list_next_var_rename_props _ ssa na ys ss nn hq ⟨Or.inl ha,hm⟩
      have hb := list_next_var_rename_lemma_1 _ ssa na ys ss nn hq
      dsimp only at he
      have hf : HOL.EVERY (fun p : Nat × Nat => p.2 < nn ∧ ¬ is_phy_var p.2)
          (((ls.map Prod.snd).zip ys).filter (fun p => !(ls.map Prod.fst).contains p.1)) := by
        rw [Aux.EVERY_iff]
        intro p hp
        have hp' := (List.mem_filter.mp hp).1
        have hy := Aux.M12PartA.zip_right _ _ p hp'
        rw [hb.2.1] at hy
        obtain ⟨i,hi',he⟩ := List.mem_map.mp hy
        have hib := List.mem_range.mp hi'
        rw [← he,hb.2.2]
        unfold is_phy_var is_alloc_var at *
        constructor <;> omega
      cases he
      exact ⟨hi.1,hi.2.1 ha,ssa_map_ok_force_rename _ ss _ ⟨hi.2.2.2,hf⟩⟩
  | MustTerminate p =>
      simp only [ssa_cc_trans] at he
      generalize hq : ssa_cc_trans bits p ssa na lt = q at he
      obtain ⟨pp,ss,nn⟩ := q
      have hi := ssa_cc_trans_props bits p ssa na lt pp ss nn hq ⟨hm,ha⟩
      cases he
      exact hi
  | Seq p q =>
      simp only [ssa_cc_trans] at he
      generalize hq : ssa_cc_trans bits p ssa na lt = qq at he
      obtain ⟨pp,ss,nn⟩ := qq
      have hi := ssa_cc_trans_props bits p ssa na lt pp ss nn hq ⟨hm,ha⟩
      generalize hr : ssa_cc_trans bits q ss nn lt = rr at he
      obtain ⟨pq,ss3,nnn⟩ := rr
      have hj := ssa_cc_trans_props bits q ss nn lt pq ss3 nnn hr ⟨hi.2.2,hi.2.1⟩
      cases he
      exact ⟨Nat.le_trans hi.1 hj.1,hj.2⟩
  | If cmp r ri p q =>
      simp only [ssa_cc_trans] at he
      generalize hq : ssa_cc_trans bits p ssa na lt = qq at he
      obtain ⟨pp,ss,nn⟩ := qq
      have hi := ssa_cc_trans_props bits p ssa na lt pp ss nn hq ⟨hm,ha⟩
      generalize hr : ssa_cc_trans bits q ssa nn lt = rr at he
      obtain ⟨pq,ss3,nnn⟩ := rr
      have hj := ssa_cc_trans_props bits q ssa nn lt pq ss3 nnn hr
        ⟨ssa_map_ok_more na nn ssa ⟨hm,hi.1⟩,hi.2.1⟩
      generalize hc : fix_inconsistencies _ ss ss3 nnn = cc at he
      obtain ⟨pc,qc,nf,sf⟩ := cc
      have hk := fix_inconsistencies_props ss ss3 nnn pc qc nf sf _ hc
        ⟨hj.2.1,ssa_map_ok_more nn nnn ss ⟨hi.2.2,hj.1⟩,hj.2.2⟩
      cases he
      dsimp only
      exact ⟨by omega,hk.2⟩
  | Alloc n cuts | FFI ffi p1 l1 p2 l2 cuts =>
      simp only [ssa_cc_trans] at he
      generalize hq : list_next_var_rename_move ssa (na+2) _ = q at he
      obtain ⟨pm,ss,nn⟩ := q
      have hi := list_next_var_rename_move_props_2 _ ssa na pm ss nn hq ⟨Or.inl ha,hm⟩
      generalize hr : list_next_var_rename_move (sptree.inter ss _) (nn+2) _ = r at he
      obtain ⟨pr,ss3,nnn⟩ := r
      have hj := list_next_var_rename_move_props_2 _ _ nn pr ss3 nnn hr
        ⟨Or.inr (hi.2.1 ha),ssa_map_ok_inter nn ss _ hi.2.2.2⟩
      cases he
      dsimp only
      exact ⟨by omega,hj.2.2.1 (hi.2.1 ha),hj.2.2.2⟩
  | Install ptr len cp dp de cuts =>
      simp only [ssa_cc_trans] at he
      generalize hq : list_next_var_rename_move ssa (na+2) _ = q at he
      obtain ⟨pm,ss,nn⟩ := q
      have hi := list_next_var_rename_move_props_2 _ ssa na pm ss nn hq ⟨Or.inl ha,hm⟩
      simp only [next_var_rename] at he
      generalize hr : list_next_var_rename_move (sptree.insert ptr (nn+2) (sptree.inter ss _)) (nn+2+4) _ = r at he
      obtain ⟨pr,ss3,nnn⟩ := r
      have hi' := ssa_map_ok_lem nn (sptree.inter ss (sptree.union cuts.1 cuts.2))
        (ssa_map_ok_inter nn ss _ hi.2.2.2)
      have hj := list_next_var_rename_move_props _ _ (nn+2+4) pr ss3 nnn hr
        ⟨Or.inl (is_alloc_var_add _ (is_stack_var_flip nn (hi.2.1 ha))),
          ssa_map_ok_extend _ ptr _ ⟨hi',by unfold is_stack_var is_phy_var at *; have := hi.2.1 ha; unfold is_stack_var at this; omega⟩⟩
      simp only [next_var_rename,hr] at he
      cases he
      exact ⟨by omega,hj.2.1 (is_alloc_var_add _ (is_stack_var_flip nn (hi.2.1 ha))),hj.2.2.2⟩
  | Call ret dest args h =>
      cases ret with
      | none =>
          simp only [ssa_cc_trans] at he
          cases he
          exact ⟨Nat.le_refl _,ha,hm⟩
      | some ret =>
          obtain ⟨rets,cuts,rh,l1,l2⟩ := ret
          simp only [ssa_cc_trans] at he
          generalize hq : list_next_var_rename_move ssa (na+2) _ = q at he
          obtain ⟨pm,ss,nn⟩ := q
          have hi := list_next_var_rename_move_props_2 _ ssa na pm ss nn hq ⟨Or.inl ha,hm⟩
          generalize hr : list_next_var_rename_move (sptree.inter ss _) (nn+2) _ = r at he
          obtain ⟨pr,sr,nr⟩ := r
          have hj := list_next_var_rename_move_props_2 _ _ nn pr sr nr hr
            ⟨Or.inr (hi.2.1 ha),ssa_map_ok_inter nn ss _ hi.2.2.2⟩
          have har := hj.2.2.1 (hi.2.1 ha)
          generalize hs : list_next_var_rename rets sr nr = s at he
          obtain ⟨ys,sy,ny⟩ := s
          have hk := list_next_var_rename_props rets sr nr ys sy ny hs ⟨Or.inl har,hj.2.2.2⟩
          generalize ht : ssa_cc_trans bits rh sy ny lt = t at he
          obtain ⟨pt,st,nt⟩ := t
          have hl := ssa_cc_trans_props bits rh sy ny lt pt st nt ht ⟨hk.2.2.2,hk.2.1 har⟩
          cases h with
          | none =>
              cases he
              dsimp only
              exact ⟨by omega,hl.2⟩
          | some h =>
              obtain ⟨n,hp,el1,el2⟩ := h
              simp only [next_var_rename] at he
              generalize hu : ssa_cc_trans bits hp (sptree.insert n nt sr) (nt+4) lt = u at he
              obtain ⟨pu,su,nu⟩ := u
              have hm' := ssa_map_ok_more nr nt sr ⟨hj.2.2.2,by omega⟩
              have hn' : ¬ is_phy_var nt := by have := hl.2.1; unfold is_alloc_var is_phy_var at *; omega
              have hm'' := ssa_map_ok_extend nt n sr ⟨hm',hn'⟩
              have hu' := ssa_cc_trans_props bits hp _ (nt+4) lt pu su nu hu
                ⟨hm'',is_alloc_var_add nt hl.2.1⟩
              generalize hc : fix_inconsistencies _ st su nu = cc at he
              obtain ⟨pc,qc,nf,sf⟩ := cc
              have hc' := fix_inconsistencies_props st su nu pc qc nf sf _ hc
                ⟨hu'.2.1,ssa_map_ok_more nt nu st ⟨hl.2.2,by omega⟩,hu'.2.2⟩
              cases he
              dsimp only
              exact ⟨by omega,hc'.2⟩
  | ShareInst op v e =>
      simp only [ssa_cc_trans,next_var_rename] at he
      split at he <;> cases he
      · exact ⟨Nat.le_refl _,ha,hm⟩
      · exact ⟨by omega,is_alloc_var_add na ha,hnext v⟩
  | Loop names body exits =>
      simp only [ssa_cc_trans] at he
      generalize hq : loop_setup names exits ssa na = q at he
      obtain ⟨ps,ss,nn⟩ := q
      have hi := Aux.M12PartA.loop_bounds names exits ssa na ps ss nn hq hm ha
      generalize hr : ssa_cc_trans bits body (sptree.inter ss names) nn ((ss,names,exits)::lt) = r at he
      obtain ⟨pb,sb,nb⟩ := r
      have hj := ssa_cc_trans_props bits body _ nn _ pb sb nb hr
        ⟨ssa_map_ok_inter nn ss names hi.2.2,hi.2.1⟩
      cases he
      dsimp only
      exact ⟨by omega,hj.2.1,ssa_map_ok_more nn nb _ ⟨ssa_map_ok_inter nn ss exits hi.2.2,hj.1⟩⟩
  | Break n | Continue n =>
      simp only [ssa_cc_trans] at he
      split at he <;> cases he <;> exact ⟨Nat.le_refl _,ha,hm⟩
termination_by structural prog
/- HOL4: LENGTH c = LENGTH d ∧ MEM (a,b) (ZIP (c,d)) ⇒ MEM a c ∧ MEM b d -/
theorem PAIR_ZIP_MEM {α β : Type} : ∀ (c : List α) (d : List β) (a : α) (b : β), c.length = d.length ∧ List.Mem (a,b) (List.zip c d) → List.Mem a c ∧ List.Mem b d := by
  intro c d a b h
  exact MEM_ZIP_weak c d a b h
/- HOL4: LENGTH a = LENGTH b ∧ ALOOKUP (ZIP (a,b)) x = SOME y ⇒ MEM x a ∧ MEM y b -/
theorem ALOOKUP_ZIP_MEM {α β : Type} : ∀ (a : List α) (b : List β) (x : α) (y : β), a.length = b.length ∧ HOL.ALOOKUP (List.zip a b) x = some y → List.Mem x a ∧ List.Mem y b := by
  rintro a b x y ⟨hl, he⟩
  exact MEM_ZIP_weak a b x y ⟨hl, (Aux.M12PartA.raw_mem_iff _ _).mpr (Aux.ALOOKUP_some_mem _ _ _ he)⟩
/- HOL4: ∀ls x f y n. LENGTH ls = LENGTH x ∧ ALL_DISTINCT (MAP f ls) ∧ n < LENGTH ls ∧ ALOOKUP (ZIP (ls,x)) (EL n ls) = SOME y ⇒ ALOOKUP (ZIP (MAP f ls,x)) (f (EL n ls)) = SOME y -/
theorem ALOOKUP_ALL_DISTINCT_REMAP {α β γ : Type} [Nonempty α] : ∀ (ls : List α) (x : List β) (f : α → γ) (y : β) (n : Nat), ls.length = x.length ∧ HOL.ALL_DISTINCT (List.map f ls) ∧ n < ls.length ∧ HOL.ALOOKUP (List.zip ls x) (HOL.EL n ls) = some y → HOL.ALOOKUP (List.zip (List.map f ls) x) (f (HOL.EL n ls)) = some y := by
  rintro ls x f y n ⟨hl, hd, _, he⟩
  apply ALOOKUP_key_remap_2 ls x f _ y
  refine ⟨?_, hl, he⟩
  rintro a b ⟨ha, hb, hab⟩
  exact (INJ_ALL_DISTINCT_MAP f ls hd).2 a b ((Aux.M12PartA.raw_mem_iff _ _).mp ha) ((Aux.M12PartA.raw_mem_iff _ _).mp hb) hab
/- HOL4: ∀st w cst ssa na res. word_exp st w = SOME res /\ word_state_eq_rel st cst /\ ssa_locals_rel na ssa st.locals cst.locals ⇒ word_exp cst (ssa_cc_trans_exp ssa w) = SOME res -/
theorem ssa_cc_trans_exp_correct {α C F : Type} (st : wordSem.state α C F) (cst : wordSem.state α C F) (w : wordLang.exp) (ssa : HOL.num_map Nat) (na : Nat) (res : word_loc α) :
  word_exp st w = some res ∧ word_state_eq_rel st cst ∧ ssa_locals_rel na ssa st.locals cst.locals → word_exp cst (ssa_cc_trans_exp ssa w) = some res := by
  rintro ⟨he,hs,hr⟩
  have hc : ∀ e, ssa_cc_trans_exp ssa e = apply_colour_exp (option_lookup ssa) e := by
    intro e
    induction e using wordLang.exp.rec
      (motive_2 := fun es => es.map (ssa_cc_trans_exp ssa) = es.map (apply_colour_exp (option_lookup ssa))) with
    | Const i => simp only [ssa_cc_trans_exp,apply_colour_exp]
    | Var n => simp only [ssa_cc_trans_exp,apply_colour_exp]
    | Lookup n => simp only [ssa_cc_trans_exp,apply_colour_exp]
    | Load e ih => simp only [ssa_cc_trans_exp,apply_colour_exp,ih]
    | Op op es ih => simp only [ssa_cc_trans_exp,apply_colour_exp,ih]
    | Shift sh a b iha ihb => simp only [ssa_cc_trans_exp,apply_colour_exp,iha,ihb]
    | nil => rfl
    | cons e es ihe ihes => simp only [List.map_cons,ihe,ihes]
  rw [hc]
  apply apply_colour_exp_lemma st cst w (option_lookup ssa) res
  refine ⟨he,hs,?_⟩
  intro n v hn hv
  exact ssa_locals_rel_get_var na ssa st cst n v ⟨hr,hv⟩
/- HOL4: ¬MEM v ls /\ LENGTH ls = LENGTH vs ⇒ get_var v (set_vars ls vs st) = get_var v st -/
theorem get_var_set_vars_notin {α C F : Type} (v : Nat) (ls : List Nat) (vs : List (word_loc α)) (st : wordSem.state α C F) : ¬ List.Mem v ls ∧ ls.length = vs.length → get_var v (set_vars ls vs st) = get_var v st := by
  intro h
  exact Aux.M12PartA.lookup_alist_absent ls vs st.locals v h.1
/- HOL4: ssa_locals_rel na ssa stl cstl ⇒ ssa_locals_rel na ssa (delete n stl) cstl -/
theorem ssa_locals_rel_delete_left {α : Type} (na n : Nat) (ssa : HOL.num_map Nat) (stl cstl : HOL.num_map α) : ssa_locals_rel na ssa stl cstl → ssa_locals_rel na ssa (sptree.delete n stl) cstl := by
  intro hrel
  rcases hrel with ⟨h1, h2⟩
  refine ⟨h1, ?_⟩
  intro x y hx
  rw [Aux.lookup_delete] at hx
  split at hx
  · contradiction
  · exact h2 x y hx
/- HOL4: ssa_map_ok na ssa /\ ssa_locals_rel na ssa stl cstl /\ is_phy_var n ⇒ ssa_locals_rel na ssa stl (delete n cstl) -/
theorem ssa_locals_rel_delete_right {α : Type} (na n : Nat) (ssa : HOL.num_map Nat) (stl cstl : HOL.num_map α) : ssa_map_ok na ssa ∧ ssa_locals_rel na ssa stl cstl ∧ is_phy_var n → ssa_locals_rel na ssa stl (sptree.delete n cstl) := by
  rintro ⟨hm, hr, hn⟩
  have hne : ∀ x y, sptree.lookup x ssa = some y → y ≠ n := by
    intro x y hy he; subst y; exact (hm x n hy).1 hn
  constructor
  · intro x y hy
    obtain ⟨v, hv⟩ := (Aux.mem_domain _ _).mp (hr.1 x y hy)
    apply (Aux.mem_domain _ _).mpr
    refine ⟨v, ?_⟩
    simpa [Aux.lookup_delete, hne x y hy] using hv
  · intro x y hy
    obtain ⟨hd, hb, hp⟩ := hr.2 x y hy
    obtain ⟨v, hv⟩ := (Aux.mem_domain _ _).mp hd
    refine ⟨hd, ?_, hp⟩
    simpa [hv, Aux.lookup_delete, hne x v hv] using hb
/- HOL4: lookup x (force_rename (REVERSE ls) ssa) = case ALOOKUP ls x of NONE => lookup x ssa | SOME y => SOME y -/
theorem lookup_force_rename_aux {α : Type} (x : Nat) (ls : List (Nat × α)) (ssa : HOL.num_map α) : sptree.lookup x (force_rename (List.reverse ls) ssa) = match HOL.ALOOKUP ls x with | none => sptree.lookup x ssa | some y => some y := by
  induction ls with
  | nil => rfl
  | cons p ps ih =>
      simp only [List.reverse_cons, Aux.M12PartA.force_rename_append, force_rename, Aux.lookup_insert, HOL.ALOOKUP]
      by_cases h : x = p.1
      · simp [h]
      · simp [h, Ne.symm h, ih]
/- HOL4: lookup x (force_rename ls ssa) = case ALOOKUP (REVERSE ls) x of NONE => lookup x ssa | SOME y => SOME y -/
theorem lookup_force_rename {α : Type} (x : Nat) (ls : List (Nat × α)) (ssa : HOL.num_map α) : sptree.lookup x (force_rename ls ssa) = match HOL.ALOOKUP (List.reverse ls) x with | none => sptree.lookup x ssa | some y => some y := by
  simpa using lookup_force_rename_aux x (List.reverse ls) ssa
/- HOL4: domain (force_rename ls ssa) = domain ssa UNION set (MAP FST ls) -/
theorem domain_force_rename {α : Type} (ls : List (Nat × α)) (ssa : HOL.num_map α) : sptree.domain (force_rename ls ssa) = HOL.UNION (sptree.domain ssa) (HOL.LIST_TO_SET (List.map Prod.fst ls)) := by
  induction ls generalizing ssa with
  | nil => funext k; apply propext; simp [force_rename, HOL.UNION, HOL.LIST_TO_SET]
  | cons p ps ih =>
      simp only [force_rename, ih, Aux.M12PartA.domain_insert]
      funext k
      apply propext
      simp [HOL.UNION, HOL.INSERT, HOL.LIST_TO_SET, or_assoc, or_left_comm]
/- HOL4: ssa_locals_rel na ssa st1 st2 /\ EVERY (λx. lookup (FST x) st1 = lookup (SND x) st2) ls /\ set (MAP SND ls) SUBSET domain st2 ⇒ ssa_locals_rel na (force_rename ls ssa) st1 st2 -/
theorem ssa_locals_rel_force_rename {α : Type} (na : Nat) (ssa : HOL.num_map Nat) (st1 st2 : HOL.num_map α) (ls : List (Nat × Nat)) :
  ssa_locals_rel na ssa st1 st2 ∧ HOL.EVERY (fun x => sptree.lookup x.1 st1 = sptree.lookup x.2 st2) ls ∧ HOL.SUBSET (HOL.LIST_TO_SET (List.map Prod.snd ls)) (sptree.domain st2) → ssa_locals_rel na (force_rename ls ssa) st1 st2 := by
  induction ls generalizing ssa with
  | nil => exact fun h => h.1
  | cons p ps ih =>
      rintro ⟨hr,hp,hs⟩
      have hh := (Aux.EVERY_iff _ _).mp hp p (by simp)
      apply ih (sptree.insert p.1 p.2 ssa)
      refine ⟨?_,(Aux.EVERY_iff _ _).mpr (fun x hx => (Aux.EVERY_iff _ _).mp hp x (by simp [hx])),?_⟩
      · constructor
        · intro x y hy
          rw [Aux.lookup_insert] at hy
          split at hy
          · cases hy
            exact hs p.2 (by change p.2 ∈ (p::ps).map Prod.snd; simp)
          · exact hr.1 x y hy
        · intro x y hy
          obtain ⟨hd,hv,ha⟩ := hr.2 x y hy
          refine ⟨?_,?_,ha⟩
          · rw [Aux.M12PartA.domain_insert]
            exact Or.inr hd
          · rw [Aux.lookup_insert]
            split
            next he => subst x; simpa only [Option.bind_some] using hh.symm.trans hy
            next => exact hv
      · intro x hx
        exact hs x (by change x ∈ (p::ps).map Prod.snd; exact List.mem_cons_of_mem _ hx)
/- HOL4: list_next_var_rename_move ssa na ls = (mov,ssa',na') /\ ALL_DISTINCT ls /\ MEM x ls /\ MEM y ls /\ option_lookup ssa' x = option_lookup ssa' y ⇒ x = y -/
theorem list_next_var_rename_move_distinct (ssa : HOL.num_map Nat) (na : Nat) (ls : List Nat) (mov : wordLang.prog) (ssa' : HOL.num_map Nat) (na' x y : Nat) : list_next_var_rename_move ssa na ls = (mov,ssa',na') ∧ HOL.ALL_DISTINCT ls ∧ List.Mem x ls ∧ List.Mem y ls ∧ option_lookup ssa' x = option_lookup ssa' y → x = y := by
  rintro ⟨he,hd,hx,hy,heq⟩
  generalize hq : list_next_var_rename ls ssa na = q
  obtain ⟨ys,ss,nn⟩ := q
  have hm := list_next_var_rename_lemma_2' ls ssa na ys ss nn hq hd
  have hdist := (list_next_var_rename_lemma_1 ls ssa na ys ss nn hq).1
  simp only [list_next_var_rename_move,hq] at he
  cases he
  have hh : HOL.ALL_DISTINCT (ls.map (option_lookup ssa')) := by simpa only [hm.1,option_lookup] using hdist
  exact (INJ_ALL_DISTINCT_MAP (option_lookup ssa') ls hh).2 x y ((Aux.M12PartA.raw_mem_iff _ _).mp hx) ((Aux.M12PartA.raw_mem_iff _ _).mp hy) heq
/- HOL4: ¬MEM h xs ⇒ get_vars xs (cs with locals := insert h h' ys) = get_vars xs (cs with locals := ys) -/
theorem get_vars_NOT_MEM {α C F : Type} (h : Nat) (xs : List Nat) (cs : wordSem.state α C F) (h' : word_loc α) (ys : HOL.num_map (word_loc α)) : ¬ List.Mem h xs → get_vars xs {cs with locals := sptree.insert h h' ys} = get_vars xs {cs with locals := ys} := by
  intro hn
  have hn' : ¬ h ∈ xs := by simpa only [Aux.M12PartA.raw_mem_iff] using hn
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      have ha : a ≠ h := by intro he; exact hn' (by simp [he])
      have ht : ¬ h ∈ xs := fun hm => hn' (by simp [hm])
      simp only [get_vars, get_var, Aux.lookup_insert, if_neg ha]
      rw [ih (fun hm => ht ((Aux.M12PartA.raw_mem_iff _ _).mp hm)) ht]
/- HOL4: ∀regs l. ALL_DISTINCT regs /\ LENGTH regs = LENGTH l /\ (∀x. MEM x regs ⇒ lookup x st.locals = lookup x (alist_insert regs l rest)) ⇒ get_vars regs st = SOME l -/
theorem get_vars_eq_alist_insert {α C F : Type} (regs : List Nat) (l : List (word_loc α)) (st : wordSem.state α C F) (rest : HOL.num_map (word_loc α)) :
  HOL.ALL_DISTINCT regs ∧ regs.length = l.length ∧ (∀ x, List.Mem x regs → sptree.lookup x st.locals = sptree.lookup x (sptree.alist_insert regs l rest)) → get_vars regs st = some l := by
  rintro ⟨hd, hl, hr⟩
  exact Aux.M12PartA.read_alist regs l st rest ((Aux.ALL_DISTINCT_iff _).mp hd) hl (fun n hn => hr n ((Aux.M12PartA.raw_mem_iff _ _).mpr hn))
/- HOL4: cut_envs (x1,x2) locs = SOME x ⇒ domain x1 SUBSET domain locs /\ domain x2 SUBSET domain locs -/
theorem cut_envs_domain_SUBSET {α : Type} (x1 x2 : HOL.num_set) (locs : HOL.num_map α) (x : HOL.num_map α × HOL.num_map α) : cut_envs (x1,x2) locs = some x → HOL.SUBSET (sptree.domain x1) (sptree.domain locs) ∧ HOL.SUBSET (sptree.domain x2) (sptree.domain locs) := by
  intro h
  by_cases h1 : HOL.SUBSET (sptree.domain x1) (sptree.domain locs)
  · by_cases h2 : HOL.SUBSET (sptree.domain x2) (sptree.domain locs)
    · exact ⟨h1, h2⟩
    · simp [cut_envs, cut_names, h1, h2] at h
  · simp [cut_envs, cut_names, h1] at h
/- HOL4: ∀f g ns. INJ f (domain ns) UNIV ⇒ ALL_DISTINCT (MAP FST (FILTER (λ(a,b). a ≠ b) (MAP (λv. (f v,g v)) (MAP FST (toAList ns))))) -/
theorem ssa_reconcile_distinct_lemma {α β : Type} (f g : Nat → α) (ns : HOL.num_map β) : HOL.INJ f (sptree.domain ns) HOL.UNIV → HOL.ALL_DISTINCT (List.map Prod.fst (List.filter (fun p => p.1 ≠ p.2) (List.map (fun v => (f v,g v)) (List.map Prod.fst (sptree.toAList ns))))) := by
  intro hi
  have hd := Aux.M12PartA.map_nodup ((sptree.toAList ns).map Prod.fst) f (Aux.M12PartA.keys_nodup ns) (by
    intro a ha b hb he
    apply hi.2 a b _ _ he
    · rw [← Aux.M12PartA.keys_domain ns]; exact ha
    · rw [← Aux.M12PartA.keys_domain ns]; exact hb)
  apply (Aux.ALL_DISTINCT_iff _).mpr
  have hs := List.Sublist.map Prod.fst (List.filter_sublist (p := fun p : α × α => decide (p.1 ≠ p.2))
    (l := ((sptree.toAList ns).map Prod.fst).map (fun v => (f v,g v))))
  apply List.Pairwise.sublist hs
  simpa only [List.map_map, Function.comp_def] using hd
/- HOL4: FILTER ... (FLAT (MAP ... L)) = MAP ... (FILTER ... L) -/
theorem ssa_reconcile_moves_eq {α : Type} [Nonempty α] (L : List Nat) (m : HOL.num_map α) (f : Nat → α) : List.filter (fun p : α × α => p.1 ≠ p.2) (List.flatten (List.map (fun v => match sptree.lookup v m with | none => [] | some cv => [(f v,cv)]) L)) = List.map (fun v => (f v, HOL.THE (sptree.lookup v m))) (List.filter (fun v => match sptree.lookup v m with | none => False | some cv => f v ≠ cv) L) := by
  induction L with
  | nil => rfl
  | cons n ns ih =>
      simp only [List.map_cons, List.flatten_cons, List.filter_append, ih]
      cases he : sptree.lookup n m with
      | none => simp [he]
      | some v => by_cases hn : f n = v <;> simp [he, hn, HOL.THE]
/- HOL4: ALL_DISTINCT (FILTER (λv. case lookup v cur_ssa of NONE => F | SOME cv => option_lookup tgt_ssa v ≠ cv) (MAP FST (toAList ns))) -/
theorem ssa_reconcile_filtered_all_distinct {α : Type} (cur_ssa tgt_ssa : HOL.num_map Nat) (ns : HOL.num_map α) : HOL.ALL_DISTINCT (List.filter (fun v => match sptree.lookup v cur_ssa with | none => False | some cv => option_lookup tgt_ssa v ≠ cv) (List.map Prod.fst (sptree.toAList ns))) := by
  apply (Aux.ALL_DISTINCT_iff _).mpr
  exact List.Pairwise.sublist List.filter_sublist (Aux.M12PartA.keys_nodup ns)
/- HOL4: ∀v. MEM v (...) ⇒ v IN domain ns /\ ∃cv. lookup v cur_ssa = SOME cv /\ option_lookup tgt_ssa v ≠ cv /\ THE (lookup v cur_ssa) = cv -/
theorem ssa_reconcile_filtered_in_dom {α : Type} (cur_ssa tgt_ssa : HOL.num_map Nat) (ns : HOL.num_map α) (v : Nat) : List.Mem v (List.filter (fun v => match sptree.lookup v cur_ssa with | none => False | some cv => option_lookup tgt_ssa v ≠ cv) (List.map Prod.fst (sptree.toAList ns))) → v ∈ sptree.domain ns ∧ ∃ cv, sptree.lookup v cur_ssa = some cv ∧ option_lookup tgt_ssa v ≠ cv ∧ (sptree.lookup v cur_ssa).getD 0 = cv := by
  intro h
  have hm := List.mem_filter.mp ((Aux.M12PartA.raw_mem_iff _ _).mp h)
  refine ⟨?_, ?_⟩
  · rw [← Aux.M12PartA.keys_domain ns]
    exact hm.1
  · cases he : sptree.lookup v cur_ssa with
    | none => simp [he] at hm
    | some cv => exact ⟨cv, rfl, by simpa [he] using hm.2, rfl⟩
/- HOL4: ∀ls cur_ssa cst. ALL_DISTINCT ls /\ (∀v. MEM v ls ⇒ ∃val. lookup (THE (lookup v cur_ssa)) cst.locals = SOME val) ⇒ ∃vs. get_vars (MAP (λv. THE (lookup v cur_ssa)) ls) cst = SOME vs /\ LENGTH vs = LENGTH ls -/
theorem ssa_reconcile_get_vars_lemma {α C F : Type} (ls : List Nat) (cur_ssa : HOL.num_map Nat) (cst : wordSem.state α C F) : HOL.ALL_DISTINCT ls ∧ (∀ v, List.Mem v ls → ∃ val, sptree.lookup (HOL.THE (sptree.lookup v cur_ssa)) cst.locals = some val) → ∃ vs, get_vars (List.map (fun v => HOL.THE (sptree.lookup v cur_ssa)) ls) cst = some vs ∧ vs.length = ls.length ∧ (∀ i, i < ls.length → sptree.lookup (HOL.THE (sptree.lookup (HOL.EL i ls) cur_ssa)) cst.locals = some (HOL.EL i vs)) := by
  rintro ⟨_,hr⟩
  let f := fun v => HOL.THE (sptree.lookup v cur_ssa)
  have hd : HOL.SUBSET (HOL.LIST_TO_SET (ls.map f)) (sptree.domain cst.locals) := by
    intro n hn
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hn
    exact (Aux.domain_iff _ _).mpr (hr v ((Aux.M12PartA.raw_mem_iff _ _).mpr hv))
  obtain ⟨vs,he,hv⟩ := get_vars_eq (ls.map f) cst hd
  refine ⟨vs,he,by simp [hv],?_⟩
  intro i hi
  rw [hv,Aux.M12PartA.el_map _ _ i (by simpa),Aux.M12PartA.el_map ls f i hi]
  have hm : HOL.EL i ls ∈ ls := by rw [Aux.EL_eq _ _ hi]; exact List.getElem_mem _
  obtain ⟨v,he⟩ := hr _ ((Aux.M12PartA.raw_mem_iff _ _).mpr hm)
  change sptree.lookup (f (HOL.EL i ls)) cst.locals = some ((sptree.lookup (f (HOL.EL i ls)) cst.locals).getD HOL.ARB)
  rw [he]
  rfl
/- HOL4: ∀ls vs i f. ALL_DISTINCT (MAP f ls) /\ i < LENGTH ls /\ LENGTH vs = LENGTH ls ⇒ ALOOKUP (ZIP (MAP f ls,vs)) (f (EL i ls)) = SOME (EL i vs) -/
theorem alookup_zip_map_some {α β γ : Type} [Nonempty α] [Nonempty β] (ls : List α) (vs : List β) (i : Nat) (f : α → γ) : HOL.ALL_DISTINCT (List.map f ls) ∧ i < ls.length ∧ vs.length = ls.length → HOL.ALOOKUP (List.zip (List.map f ls) vs) (f (HOL.EL i ls)) = some (HOL.EL i vs) := by
  induction ls generalizing vs i with
  | nil => simp
  | cons a ls ih =>
      rintro ⟨hd,hi,hl⟩
      cases vs with
      | nil => simp at hl
      | cons v vs =>
          obtain ⟨ha,hd⟩ := List.nodup_cons.mp ((Aux.ALL_DISTINCT_iff _).mp hd)
          cases i with
          | zero => simp [HOL.EL,HOL.HD,HOL.ALOOKUP]
          | succ i =>
              have hi' : i < ls.length := by simpa using hi
              have hm : HOL.EL i ls ∈ ls := by rw [Aux.EL_eq _ _ hi']; exact List.getElem_mem _
              have hn : f a ≠ f (HOL.EL i ls) := by
                intro he
                exact ha (List.mem_map.mpr ⟨_,hm,he.symm⟩)
              simpa only [List.map_cons,List.zip_cons_cons,HOL.ALOOKUP,HOL.EL,HOL.TL,if_neg hn] using
                ih vs i ⟨(Aux.ALL_DISTINCT_iff _).mpr hd,hi',by simpa using hl⟩
/- HOL4: ∀ls vs n ns f. INJ f (domain ns) UNIV /\ n IN domain ns /\ ¬MEM n ls /\ (∀v. MEM v ls ⇒ v IN domain ns) /\ LENGTH vs = LENGTH ls ⇒ ALOOKUP (ZIP (MAP f ls,vs)) (f n) = NONE -/
theorem alookup_zip_map_option_lookup_none {α β γ : Type} (ls : List Nat) (vs : List β) (n : Nat) (ns : HOL.num_map α) (f : Nat → γ) : HOL.INJ f (sptree.domain ns) HOL.UNIV ∧ n ∈ sptree.domain ns ∧ ¬ List.Mem n ls ∧ (∀ v, List.Mem v ls → v ∈ sptree.domain ns) ∧ vs.length = ls.length → HOL.ALOOKUP (List.zip (List.map f ls) vs) (f n) = none := by
  rintro ⟨hi, hn, hnot, hdom, _⟩
  rw [Aux.M12PartA.alookup_zip_remap ls vs f n]
  · apply (Aux.ALOOKUP_none_iff _ _).mpr
    intro hv
    obtain ⟨p, hp, he⟩ := List.mem_map.mp hv
    obtain ⟨k, v⟩ := p
    cases he
    exact hnot ((Aux.M12PartA.raw_mem_iff _ _).mpr (Aux.M12PartA.zip_mem_left _ _ _ _ hp))
  · intro x hx
    constructor
    · intro he
      exact hi.2 x n (hdom x ((Aux.M12PartA.raw_mem_iff _ _).mpr hx)) hn he
    · intro he; rw [he]
/- HOL4: ssa_locals_rel na cur_ssa st_locs cst.locals /\ INJ (option_lookup tgt_ssa) (domain ns) UNIV ⇒ ∃cst'. evaluate (ssa_reconcile cur_ssa tgt_ssa ns,cst) = (NONE,cst') /\ word_state_eq_rel cst cst' /\ strong_locals_rel ... -/

theorem _root_.Aux.M12PartA.reconcile_list (keys : List Nat) (cur tgt : HOL.num_map Nat) :
    (keys.flatMap (fun v => match sptree.lookup v cur with
      | none => []
      | some cv => if option_lookup tgt v = cv then [] else [(option_lookup tgt v,cv)])) =
    (keys.filter (fun v => match sptree.lookup v cur with
      | none => False
      | some cv => option_lookup tgt v ≠ cv)).map
        (fun v => (option_lookup tgt v,option_lookup cur v)) := by
  induction keys with
  | nil => rfl
  | cons v keys ih =>
      cases he : sptree.lookup v cur with
      | none => simp [he,ih]
      | some cv =>
          have hopt : option_lookup cur v = cv := by simp only [option_lookup,he,Option.getD_some]
          by_cases hv : option_lookup tgt v = cv <;>
            simp only [List.flatMap_cons,List.filter_cons,he] <;> simp [hv,ih,hopt]

theorem evaluate_ssa_reconcile {α β C F : Type} (na : Nat) (cur_ssa tgt_ssa : HOL.num_map Nat) (st_locs : HOL.num_map (word_loc α)) (ns : HOL.num_map β) (cst : wordSem.state α C F) : ssa_locals_rel na cur_ssa st_locs cst.locals ∧ HOL.INJ (option_lookup tgt_ssa) (sptree.domain ns) HOL.UNIV → ∃ cst', evaluate (ssa_reconcile cur_ssa tgt_ssa ns,cst) = (none,cst') ∧ word_state_eq_rel cst cst' ∧ strong_locals_rel (option_lookup tgt_ssa) (sptree.domain ns) st_locs cst'.locals := by
  rintro ⟨hr,hi⟩
  let ls := ((sptree.toAList ns).map Prod.fst).filter (fun v =>
    match sptree.lookup v cur_ssa with | none => False | some cv => option_lookup tgt_ssa v ≠ cv)
  let moves := ls.map (fun v => (option_lookup tgt_ssa v,option_lookup cur_ssa v))
  have hmem : ∀ v ∈ ls, sptree.domain ns v ∧ ∃ cv, sptree.lookup v cur_ssa = some cv ∧ option_lookup tgt_ssa v ≠ cv := by
    intro v hv
    obtain ⟨hd,cv,hcv,hne,_⟩ := ssa_reconcile_filtered_in_dom cur_ssa tgt_ssa ns v hv
    exact ⟨hd,cv,hcv,hne⟩
  have hd : (moves.map Prod.fst).Nodup := by
    have h := Aux.M12PartA.map_nodup ls (option_lookup tgt_ssa)
      ((Aux.ALL_DISTINCT_iff _).mp (ssa_reconcile_filtered_all_distinct cur_ssa tgt_ssa ns))
      (fun a ha b hb he => hi.2 a b (hmem a ha).1 (hmem b hb).1 he)
    simpa only [moves,List.map_map] using h
  have hsrc : HOL.SUBSET (HOL.LIST_TO_SET (moves.map Prod.snd)) (sptree.domain cst.locals) := by
    intro k hk
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hk
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    obtain ⟨_,cv,hcv,_⟩ := hmem v hv
    simpa only [option_lookup,hcv,Option.getD_some] using hr.1 v cv hcv
  obtain ⟨vals,hread,hvals⟩ := get_vars_eq (moves.map Prod.snd) cst hsrc
  have hresult : evaluate (ssa_reconcile cur_ssa tgt_ssa ns,cst) =
      (none,set_vars (moves.map Prod.fst) vals cst) := by
    have hprog : ssa_reconcile cur_ssa tgt_ssa ns =
        (if moves = [] then .Skip else .Move 1 moves) :=
      congrArg (fun ms : List (Nat × Nat) => if ms = [] then wordLang.Skip else .Move 1 ms)
        (Aux.M12PartA.reconcile_list ((sptree.toAList ns).map Prod.fst) cur_ssa tgt_ssa)
    rw [hprog]
    by_cases he : moves = []
    · simp only [he,List.map_nil,get_vars,Option.some.injEq] at hread
      subst vals
      simp only [he,ite_true,evaluate,List.map_nil,set_vars,sptree.alist_insert]
    · rw [if_neg he,evaluate,if_pos ((Aux.ALL_DISTINCT_iff _).mpr hd),hread]
  refine ⟨set_vars (moves.map Prod.fst) vals cst,hresult,by simp [word_state_eq_rel,set_vars],?_⟩
  intro n v hn hv
  obtain ⟨dn,hbind,_⟩ := hr.2 n v hv
  obtain ⟨cv,hcv⟩ := (Aux.domain_iff _ _).mp dn
  have hval : sptree.lookup cv cst.locals = some v := by simpa only [hcv,Option.bind_some] using hbind
  change sptree.lookup (option_lookup tgt_ssa n) (sptree.alist_insert (moves.map Prod.fst) vals cst.locals) = some v
  by_cases he : option_lookup tgt_ssa n = cv
  · have hnot : option_lookup tgt_ssa n ∉ moves.map Prod.fst := by
      intro hm
      obtain ⟨p,hp,hp'⟩ := List.mem_map.mp hm
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
      have han : a = n := hi.2 a n (hmem a ha).1 hn hp'
      subst a
      exact (hmem n ha).2.choose_spec.2 (by
        have heq := (hmem n ha).2.choose_spec.1
        have hcv' := Option.some.inj (heq.symm.trans hcv)
        simpa only [hcv'] using he)
    rw [Aux.M12PartA.lookup_alist_absent _ _ _ _ hnot,he,hval]
  · have hnl : n ∈ ls := by
      apply List.mem_filter.mpr
      constructor
      · change HOL.LIST_TO_SET ((sptree.toAList ns).map Prod.fst) n
        rw [Aux.M12PartA.keys_domain]
        exact hn
      · simpa only [hcv,decide_eq_true_eq] using he
    rw [hvals]
    have hc := Aux.M12PartA.copy_lookup moves cst.locals cst.locals
      (HOL.ARB : word_loc α) hd (option_lookup tgt_ssa n) (option_lookup cur_ssa n)
      (List.mem_map.mpr ⟨n,hnl,rfl⟩)
    simpa only [moves,List.map_map,Function.comp_def,option_lookup,hcv,Option.getD_some,hval] using hc
/- HOL4: ∀rs h (v:'a word_loc) m. FOLDR (λr loc. insert r v loc) (insert h v m) rs = insert h v (FOLDR (λr loc. insert r v loc) m rs) -/
theorem foldr_insert_const_swap {α : Type} (rs : List Nat) (h : Nat) (v : word_loc α) (m : HOL.num_map (word_loc α)) : HOL.FOLDR (fun r loc => sptree.insert r v loc) (sptree.insert h v m) rs = sptree.insert h v (HOL.FOLDR (fun r loc => sptree.insert r v loc) m rs) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
      simpa only [HOL.FOLDR,List.foldr_cons,ih] using
        Aux.M12PartA.insert_const_comm v r h (HOL.FOLDR (fun r loc => sptree.insert r v loc) m rs)
/- HOL4: evaluate fake constant chain -/
theorem evaluate_fake_const_chain {α C F : Type} (rs : List Nat) (cst : wordSem.state α C F) : evaluate (HOL.FOLDR wordLang.Seq wordLang.Skip (List.map (fun r => fake_move r) rs),cst) = (none,{cst with locals := HOL.FOLDR (fun r loc => sptree.insert r (.Word 0) loc) cst.locals rs}) := by
  induction rs generalizing cst with
  | nil => simp [HOL.FOLDR,evaluate]
  | cons r rs ih =>
      simp only [HOL.FOLDR,List.map_cons,List.foldr_cons]
      rw [evaluate]
      simp only [fake_move]
      rw [evaluate]
      simp only [inst,assign,word_exp,set_var,Option.map_some,fix_clock,Nat.min_self,
        Prod.fst,Prod.snd,ite_true]
      simp only [HOL.FOLDR,fake_move] at ih
      rw [ih]
      have hn : HOL.Num 0 = 0 := by
        have he : ∃ n : Nat, if (0 : Int) ≤ 0 then (0 : Int) = n else (0 : Int) = -(n : Int) :=
          ⟨0, by simp⟩
        have hs := Classical.epsilon_spec he
        change (if (0 : Int) ≤ 0 then (0 : Int) = HOL.Num 0 else (0 : Int) = -(HOL.Num 0 : Int)) at hs
        simp only [Int.le_refl,if_true] at hs
        omega
      have hz : HOL.i2w (α := α) 0 = 0 := by simp [HOL.i2w,HOL.n2w,hn]
      rw [hz]
      have hs := foldr_insert_const_swap rs r (.Word (α := α) 0) cst.locals
      simp only [HOL.FOLDR] at hs
      rw [hs]
/- HOL4: ∀rs (cst:('a,'b,'c) wordSem$state). let rcst = SND (evaluate (FOLDR Seq Skip (MAP (λr. (fake_move r):wordLang$prog) rs), cst)) in word_state_eq_rel cst rcst ∧ domain rcst.locals = domain cst.locals ∪ set rs ∧ (∀r. ¬ MEM r rs ⇒ lookup r rcst.locals = lookup r cst.locals) ∧ (∀r. MEM r rs ⇒ lookup r rcst.locals = SOME (Word 0w)) -/
theorem evaluate_fake_const_chain_locals {α C F : Type} (rs : List Nat) (cst : wordSem.state α C F) : let rcst := (evaluate (HOL.FOLDR wordLang.Seq wordLang.Skip (List.map fake_move rs),cst)).2; word_state_eq_rel cst rcst ∧ sptree.domain rcst.locals = HOL.UNION (sptree.domain cst.locals) (HOL.LIST_TO_SET rs) ∧ (∀ r, ¬ List.Mem r rs → sptree.lookup r rcst.locals = sptree.lookup r cst.locals) ∧ (∀ r, List.Mem r rs → sptree.lookup r rcst.locals = some (.Word 0)) := by
  rw [evaluate_fake_const_chain]
  dsimp only
  have hl : ∀ r, sptree.lookup r (HOL.FOLDR (fun r loc => sptree.insert r (.Word 0) loc) cst.locals rs) =
      if r ∈ rs then some (.Word 0) else sptree.lookup r cst.locals := by
    intro r
    induction rs with
    | nil => simp [HOL.FOLDR]
    | cons a rs ih =>
        simp only [HOL.FOLDR] at ih
        simp only [HOL.FOLDR,List.foldr_cons,Aux.lookup_insert,List.mem_cons]
        by_cases h : r = a
        · simp [h]
        · simpa only [h,if_false,false_or] using ih
  refine ⟨by simp [word_state_eq_rel], ?_, ?_, ?_⟩
  · funext r
    apply propext
    simp only [Aux.domain_iff,hl,HOL.UNION,HOL.LIST_TO_SET]
    by_cases h : r ∈ rs <;> simp [h]
  · intro r hr
    rw [hl,if_neg (fun h => hr ((Aux.M12PartA.raw_mem_iff _ _).mpr h))]
  · intro r hr
    rw [hl,if_pos ((Aux.M12PartA.raw_mem_iff _ _).mp hr)]
theorem _root_.Aux.M12PartA.rename_zero_rel {α : Type} (ls : List Nat)
    (ssa : HOL.num_map Nat) (na : Nat) (src tgt : HOL.num_map (word_loc α))
    (hr : ssa_locals_rel na ssa src tgt) (hm : ssa_map_ok na ssa) (ha : is_alloc_var na)
    (hn : ∀ x ∈ ls, sptree.lookup x src = none) :
    let q := list_next_var_rename ls ssa na
    ssa_locals_rel q.2.2 q.2.1 src
      (HOL.FOLDR (fun n loc => sptree.insert n (.Word 0) loc) tgt q.1) := by
  induction ls generalizing ssa na tgt with
  | nil => exact hr
  | cons a ls ih =>
      have hr' := Aux.M12PartA.rebind_fresh na a ssa src tgt (.Word 0) hr hm (by
        intro w hw
        rw [hn a List.mem_cons_self] at hw
        cases hw)
      have hnp : ¬ is_phy_var na := by unfold is_alloc_var at ha; unfold is_phy_var; omega
      have hi := ih (sptree.insert a na ssa) (na+4) (sptree.insert na (.Word 0) tgt)
        hr' (ssa_map_ok_extend na a ssa ⟨hm,hnp⟩) (is_alloc_var_add na ha)
        (fun x hx => hn x (List.mem_cons_of_mem a hx))
      simp only [list_next_var_rename,next_var_rename] at hi ⊢
      generalize hq : list_next_var_rename ls (sptree.insert a na ssa) (na+4) = q at *
      obtain ⟨ys,ss,nn⟩ := q
      dsimp only at hi ⊢
      simpa only [HOL.FOLDR,List.foldr_cons,← foldr_insert_const_swap] using hi

theorem _root_.Aux.M12PartA.rename_append (xs ys : List Nat) (ssa : HOL.num_map Nat) (na : Nat) :
    list_next_var_rename (xs ++ ys) ssa na =
      let q := list_next_var_rename xs ssa na
      let r := list_next_var_rename ys q.2.1 q.2.2
      (q.1 ++ r.1,r.2.1,r.2.2) := by
  induction xs generalizing ssa na with
  | nil => rfl
  | cons a xs ih =>
      simp only [List.cons_append,list_next_var_rename,next_var_rename,ih]

theorem _root_.Aux.M12PartA.rename_injective (ls : List Nat) (ssa : HOL.num_map Nat)
    (na : Nat) (hd : HOL.ALL_DISTINCT ls) :
    let q := list_next_var_rename ls ssa na
    ∀ x ∈ ls, ∀ y ∈ ls, option_lookup q.2.1 x = option_lookup q.2.1 y → x = y := by
  have hm := list_next_var_rename_lemma_2 ls ssa na hd
  have hs := (list_next_var_rename_lemma_1 ls ssa na _ _ _ rfl).1
  rw [hm.1] at hs
  dsimp only
  intro x hx y hy
  exact (INJ_ALL_DISTINCT_MAP (option_lookup (list_next_var_rename ls ssa na).2.1) ls hs).2 x y hx hy

/- HOL4: ∀ (st:('a,'b,'c) wordSem$state) cst ssa na names exit_names setup_prog ssa_refreshed na_refreshed. word_state_eq_rel st cst ∧ ssa_locals_rel na ssa st.locals cst.locals ∧ ssa_map_ok na ssa ∧ is_alloc_var na ∧ loop_setup names exit_names ssa na = (setup_prog,ssa_refreshed,na_refreshed) ⇒ ∃rcst. evaluate (setup_prog, cst) = (NONE,rcst) ∧ word_state_eq_rel st rcst ∧ ssa_locals_rel na_refreshed ssa_refreshed st.locals rcst.locals ∧ na ≤ na_refreshed ∧ is_alloc_var na_refreshed ∧ ssa_map_ok na_refreshed ssa_refreshed ∧ domain ssa_refreshed = domain ssa ∪ domain (union names exit_names) ∧ INJ (option_lookup ssa_refreshed) (domain names) UNIV ∧ INJ (option_lookup ssa_refreshed) (domain exit_names) UNIV ∧ (∀v. v ∈ domain ssa_refreshed ⇒ option_lookup ssa_refreshed v ∈ domain rcst.locals) -/
theorem loop_setup_correct {α C F : Type} (st : wordSem.state α C F) (cst : wordSem.state α C F) (ssa : HOL.num_map Nat) (na : Nat) (names exit_names : HOL.num_map Unit) (setup_prog : wordLang.prog) (ssa_refreshed : HOL.num_map Nat) (na_refreshed : Nat) : word_state_eq_rel st cst ∧ ssa_locals_rel na ssa st.locals cst.locals ∧ ssa_map_ok na ssa ∧ is_alloc_var na ∧ loop_setup names exit_names ssa na = (setup_prog,ssa_refreshed,na_refreshed) → ∃ rcst, evaluate (setup_prog,cst) = (none,rcst) ∧ word_state_eq_rel st rcst ∧ ssa_locals_rel na_refreshed ssa_refreshed st.locals rcst.locals ∧ na ≤ na_refreshed ∧ is_alloc_var na_refreshed ∧ ssa_map_ok na_refreshed ssa_refreshed ∧ sptree.domain ssa_refreshed = HOL.UNION (sptree.domain ssa) (sptree.domain (sptree.union names exit_names)) ∧ (∀ x y, sptree.domain names x → sptree.domain names y → option_lookup ssa_refreshed x = option_lookup ssa_refreshed y → x = y) ∧ (∀ x y, sptree.domain exit_names x → sptree.domain exit_names y → option_lookup ssa_refreshed x = option_lookup ssa_refreshed y → x = y) ∧ (∀ v, sptree.domain ssa_refreshed v → sptree.domain rcst.locals (option_lookup ssa_refreshed v)) := by
  rintro ⟨hs,hr,hm,ha,he⟩
  have hb := Aux.M12PartA.loop_bounds names exit_names ssa na setup_prog ssa_refreshed na_refreshed he hm ha
  let allVars := (sptree.toAList (sptree.union names exit_names)).map Prod.fst
  let ext := allVars.filter fun v => sptree.lookup v ssa = none
  let ref := allVars.filter fun v => (sptree.lookup v ssa).isSome
  have hda : allVars.Nodup := Aux.M12PartA.keys_nodup _
  have hde : HOL.ALL_DISTINCT ext := (Aux.ALL_DISTINCT_iff _).mpr (hda.filter _)
  have hdr : HOL.ALL_DISTINCT ref := (Aux.ALL_DISTINCT_iff _).mpr (hda.filter _)
  have hdcat : HOL.ALL_DISTINCT (ext ++ ref) := by
    apply (Aux.ALL_DISTINCT_iff _).mpr
    apply List.nodup_append.mpr
    refine ⟨(Aux.ALL_DISTINCT_iff _).mp hde,(Aux.ALL_DISTINCT_iff _).mp hdr,?_⟩
    intro x hx y hy heq
    subst y
    have hx := (List.mem_filter.mp hx).2
    have hy := (List.mem_filter.mp hy).2
    simp_all
  have hmem : ∀ x, x ∈ ext ++ ref ↔ sptree.domain (sptree.union names exit_names) x := by
    intro x
    rw [← Aux.M12PartA.keys_domain]
    change x ∈ ext ++ ref ↔ x ∈ allVars
    cases hx : sptree.lookup x ssa <;> simp [ext,ref,hx]
  have hn : ∀ x ∈ ext, sptree.lookup x st.locals = none := by
    intro x hx
    have hnx : sptree.lookup x ssa = none := by simpa [ext] using (List.mem_filter.mp hx).2
    cases hv : sptree.lookup x st.locals with
    | none => rfl
    | some v =>
        obtain ⟨w,hw⟩ := (Aux.domain_iff _ _).mp (hr.2 x v hv).1
        simp [hnx] at hw
  generalize hq : list_next_var_rename ext ssa na = q
  obtain ⟨ys,ss1,nn1⟩ := q
  have hp := list_next_var_rename_props ext ssa na ys ss1 nn1 hq ⟨Or.inl ha,hm⟩
  have hmaps := list_next_var_rename_lemma_2' ext ssa na ys ss1 nn1 hq hde
  let mid : wordSem.state α C F := {cst with locals := HOL.FOLDR (fun n loc => sptree.insert n (.Word 0) loc) cst.locals ys}
  have hmid : word_state_eq_rel cst mid := by simp [mid,word_state_eq_rel]
  have hzero := Aux.M12PartA.rename_zero_rel ext ssa na st.locals cst.locals hr hm ha hn
  rw [hq] at hzero
  have hsub : HOL.SUBSET (HOL.LIST_TO_SET ref) (sptree.domain ss1) := by
    intro x hx
    rw [hmaps.2.1]
    apply Or.inl
    have hx := (List.mem_filter.mp hx).2
    cases hv : sptree.lookup x ssa with
    | none => simp_all
    | some v => exact (Aux.domain_iff _ _).mpr ⟨v,hv⟩
  have hmove := Aux.M12PartA.rename_move_preserve st.locals ss1 nn1 ref mid hzero hsub hdr hp.2.2.2
  generalize hq2 : list_next_var_rename ref ss1 nn1 = q2
  obtain ⟨ys2,ss2,nn2⟩ := q2
  let mov := wordLang.Move 0 (List.zip ys2 (ref.map (option_lookup ss1)))
  have hmov : list_next_var_rename_move ss1 nn1 ref = (mov,ss2,nn2) := by
    simp only [list_next_var_rename_move,hq2,mov]
  change (let q := list_next_var_rename ext ssa na
          let r := list_next_var_rename_move q.2.1 q.2.2 ref
          (wordLang.Seq (HOL.FOLDR wordLang.Seq wordLang.Skip (q.1.map fake_move)) r.1,r.2.1,r.2.2)) = _ at he
  simp only [hq,hmov] at he
  cases he
  rw [hmov] at hmove
  dsimp only at hmove
  have hcat : list_next_var_rename (ext ++ ref) ssa na = (ys ++ ys2,ssa_refreshed,na_refreshed) := by
    rw [Aux.M12PartA.rename_append,hq]
    exact congrArg (fun q => (ys ++ q.1,q.2.1,q.2.2)) hq2
  have hdom := (list_next_var_rename_lemma_2' (ext ++ ref) ssa na _ _ _ hcat hdcat).2.1
  have hinj := Aux.M12PartA.rename_injective (ext ++ ref) ssa na hdcat
  rw [hcat] at hinj
  have heval : evaluate (HOL.FOLDR wordLang.Seq wordLang.Skip (ys.map fake_move),cst) = (none,mid) :=
    evaluate_fake_const_chain ys cst
  refine ⟨(evaluate (mov,mid)).2,?_,Aux.M12PartA.state_rel_trans hs
      (Aux.M12PartA.state_rel_trans hmid hmove.2.2.1),hmove.2.1,hb.1,hb.2.1,hb.2.2,?_,?_,?_,?_⟩
  · rw [Aux.M12PartA.seq_state _ _ cst mid heval hmid]
    exact Prod.ext hmove.1 rfl
  · rw [hdom]
    funext x
    apply propext
    exact or_congr Iff.rfl (hmem x)
  · intro x y hx hy heq
    exact hinj x ((hmem x).mpr (by rw [Aux.M12PartA.domain_union]; exact Or.inl hx))
      y ((hmem y).mpr (by rw [Aux.M12PartA.domain_union]; exact Or.inl hy)) heq
  · intro x y hx hy heq
    exact hinj x ((hmem x).mpr (by rw [Aux.M12PartA.domain_union]; exact Or.inr hx))
      y ((hmem y).mpr (by rw [Aux.M12PartA.domain_union]; exact Or.inr hy)) heq
  · intro x hx
    obtain ⟨v,hv⟩ := (Aux.domain_iff _ _).mp hx
    simpa only [option_lookup,hv,Option.getD_some] using hmove.2.1.1 x v hv
/- HOL4: evaluate (P,s) = (NONE,t) ⇒ evaluate (Seq P Q,s) = evaluate (Q,t) -/
theorem evaluate_seq_collapse {α C F : Type} (P Q : wordLang.prog) (s t : wordSem.state α C F) : evaluate (P,s) = (none,t) → evaluate (.Seq P Q,s) = evaluate (Q,t) := by
  intro he
  rw [evaluate,fix_clock_evaluate,he]
  rfl
/- HOL4: cut_env (a, fromAList (MAP (g:num#unit -> num#unit) (toAList LN))) v = cut_env (a,LN) v -/
theorem cut_env_fromAList_LN {α : Type} (a : HOL.num_set) (v : HOL.num_map α)
    (g : Nat × Unit → Nat × Unit) :
    cut_env (a, sptree.fromAList (List.map g (sptree.toAList HOL.LN))) v = cut_env (a, HOL.LN) v := by
  rfl
/- HOL4: ∀(st:('a,'b,'c) wordSem$state) cst ssa_refreshed na_refreshed names body exit_names lt body' ssa' na'. word_state_eq_rel st cst ∧ strong_locals_rel (option_lookup ssa_refreshed) (domain names) st.locals cst.locals ∧ (∀v. v ∈ domain names ⇒ option_lookup ssa_refreshed v ∈ domain cst.locals) ∧ ssa_map_ok na_refreshed ssa_refreshed ∧ is_alloc_var na_refreshed ∧ every_var bits (λx. x < na_refreshed) body ∧ INJ (option_lookup ssa_refreshed) (domain names) UNIV ∧ INJ (option_lookup ssa_refreshed) (domain exit_names) UNIV ∧ domain names ⊆ domain ssa_refreshed ∧ domain exit_names ⊆ domain ssa_refreshed ∧ EVERY (λx. x < na_refreshed) (MAP FST (toAList names)) ∧ EVERY (λx. x < na_refreshed) (MAP FST (toAList exit_names)) ∧ lt_ok lt ∧ ssa_cc_trans bits body (inter ssa_refreshed names) na_refreshed ((ssa_refreshed,names,exit_names)::lt) = (body',ssa',na') ∧ (∀(st':('a,'b,'c) wordSem$state) cst' ssa'' na'' lt'. word_state_eq_rel st' cst' ∧ ssa_locals_rel na'' ssa'' st'.locals cst'.locals ∧ is_alloc_var na'' ∧ every_var bits (λx. x < na'') body ∧ ssa_map_ok na'' ssa'' ∧ lt_ok lt' ⇒ ∃perm'. (let (res,rst) = evaluate (body,st' with permute := perm') in res = SOME Error ∨ (let (prog',ssaB,naB) = ssa_cc_trans bits body ssa'' na'' lt'; (res',rcst) = evaluate (prog',cst') in res = res' ∧ word_state_eq_rel rst rcst ∧ case res of NONE => ssa_locals_rel naB ssaB rst.locals rcst.locals | SOME (Break n) => (case oEL n lt' of NONE => T | SOME (tgt_ssa,_,exit_names) => strong_locals_rel (option_lookup tgt_ssa) (domain exit_names) rst.locals rcst.locals) | SOME (Continue n') => (case oEL n' lt' of NONE => T | SOME (tgt_ssa,names,_) => strong_locals_rel (option_lookup tgt_ssa) (domain names) rst.locals rcst.locals) | SOME _ => rst.locals = rcst.locals))) ⇒ let back_moves = ssa_reconcile ssa' ssa_refreshed names in let body_final = if back_moves = Skip then body' else Seq body' back_moves in let ssa_names = apply_nummap_key (option_lookup ssa_refreshed) names in let ssa_exit = apply_nummap_key (option_lookup ssa_refreshed) exit_names in ∀res' rcst. evaluate (Loop ssa_names body_final ssa_exit,cst) = (res',rcst) ⇒ ∃perm'. (λ(res,rst). res = SOME Error ∨ res = res' ∧ word_state_eq_rel rst rcst ∧ case res of NONE => ssa_locals_rel na' (inter ssa_refreshed exit_names) rst.locals rcst.locals | SOME (Break n) => (case oEL n lt of NONE => T | SOME (tgt_ssa,_,exit_names) => strong_locals_rel (option_lookup tgt_ssa) (domain exit_names) rst.locals rcst.locals) | SOME (Continue n') => (case oEL n' lt of NONE => T | SOME (tgt_ssa,names,_) => strong_locals_rel (option_lookup tgt_ssa) (domain names) rst.locals rcst.locals) | SOME _ => rst.locals = rcst.locals) (evaluate (Loop names body exit_names,st with permute := perm')) -/
theorem ssa_cc_trans_Loop_helper {α C F : Type} (bits : Nat) :
  ∀ (st : wordSem.state α C F) (cst : wordSem.state α C F) (ssa_refreshed : HOL.num_map Nat) (na_refreshed : Nat)
    (names : HOL.num_map Unit) (body : wordLang.prog) (exit_names : HOL.num_map Unit)
    (lt : List (HOL.num_map Nat × HOL.num_map Unit × HOL.num_map Unit))
    (body' : wordLang.prog) (ssa' : HOL.num_map Nat) (na' : Nat),
    word_state_eq_rel st cst ∧
    strong_locals_rel (option_lookup ssa_refreshed) (sptree.domain names) st.locals cst.locals ∧
    (∀ v, sptree.domain names v → sptree.domain cst.locals (option_lookup ssa_refreshed v)) ∧
    ssa_map_ok na_refreshed ssa_refreshed ∧ is_alloc_var na_refreshed ∧
    every_var bits (fun x => x < na_refreshed) body ∧
    HOL.INJ (option_lookup ssa_refreshed) (sptree.domain names) HOL.UNIV ∧
    HOL.INJ (option_lookup ssa_refreshed) (sptree.domain exit_names) HOL.UNIV ∧
    HOL.SUBSET (sptree.domain names) (sptree.domain ssa_refreshed) ∧
    HOL.SUBSET (sptree.domain exit_names) (sptree.domain ssa_refreshed) ∧
    HOL.EVERY (fun x => x < na_refreshed) (List.map Prod.fst (sptree.toAList names)) ∧
    HOL.EVERY (fun x => x < na_refreshed) (List.map Prod.fst (sptree.toAList exit_names)) ∧
    lt_ok lt ∧
    ssa_cc_trans bits body (sptree.inter ssa_refreshed names) na_refreshed
      ((ssa_refreshed,names,exit_names)::lt) = (body',ssa',na') ∧
    (∀ (st' cst' : wordSem.state α C F) (ssa'' : HOL.num_map Nat) (na'' : Nat)
       (lt' : List (HOL.num_map Nat × HOL.num_map Unit × HOL.num_map Unit)),
      word_state_eq_rel st' cst' ∧ ssa_locals_rel na'' ssa'' st'.locals cst'.locals ∧
      is_alloc_var na'' ∧ every_var bits (fun x => x < na'') body ∧
      ssa_map_ok na'' ssa'' ∧ lt_ok lt' →
      ∃ perm',
        let q := evaluate (body,{st' with permute := perm'})
        q.1 = some .Error ∨
          let tr := ssa_cc_trans bits body ssa'' na'' lt'
          let q' := evaluate (tr.1,cst')
          q.1 = q'.1 ∧ word_state_eq_rel q.2 q'.2 ∧
            match q.1 with
            | none => ssa_locals_rel tr.2.2 tr.2.1 q.2.locals q'.2.locals
            | some (.Break n) => match oEL n lt' with
                | none => True
                | some (tgt_ssa,_,exit_names) => strong_locals_rel (option_lookup tgt_ssa) (sptree.domain exit_names) q.2.locals q'.2.locals
            | some (.Continue n') => match oEL n' lt' with
                | none => True
                | some (tgt_ssa,names,_) => strong_locals_rel (option_lookup tgt_ssa) (sptree.domain names) q.2.locals q'.2.locals
            | some _ => q.2.locals = q'.2.locals) →
    let back_moves := ssa_reconcile ssa' ssa_refreshed names
    let body_final := if back_moves = wordLang.Skip then body' else wordLang.Seq body' back_moves
    let ssa_names := apply_nummap_key (option_lookup ssa_refreshed) names
    let ssa_exit := apply_nummap_key (option_lookup ssa_refreshed) exit_names
    ∀ (res' : Option (wordSem.result α)) (rcst : wordSem.state α C F),
      evaluate ((.Loop ssa_names body_final ssa_exit),cst) = (res',rcst) →
      ∃ perm',
        let q := evaluate ((.Loop names body exit_names),{st with permute := perm'})
        q.1 = some .Error ∨
          q.1 = res' ∧ word_state_eq_rel q.2 rcst ∧
            match q.1 with
            | none => ssa_locals_rel na' (sptree.inter ssa_refreshed exit_names) q.2.locals rcst.locals
            | some (.Break n) => match oEL n lt with
                | none => True
                | some (tgt_ssa,_,exit_names) => strong_locals_rel (option_lookup tgt_ssa) (sptree.domain exit_names) q.2.locals rcst.locals
            | some (.Continue n') => match oEL n' lt with
                | none => True
                | some (tgt_ssa,names,_) => strong_locals_rel (option_lookup tgt_ssa) (sptree.domain names) q.2.locals rcst.locals
            | some _ => q.2.locals = rcst.locals := by
  set_option pp.structureInstances false in
  rintro st cst ss na names body exits lt bp bs bn
    ⟨hs,hl,_,hm,ha,hvars,hin,hout,hdin,hdout,hbin,hbout,hlt,htrans,ih⟩
  letI : Nonempty C := ⟨(st.compile_oracle 0).1⟩
  letI : Nonempty F := ⟨st.ffi.ffi_state⟩
  let f := option_lookup ss
  let back := ssa_reconcile bs ss names
  let final := if back = wordLang.Skip then bp else wordLang.Seq bp back
  let post (r : Option (wordSem.result α)) (s t : wordSem.state α C F) : Prop :=
    match r with
    | none => ssa_locals_rel bn (sptree.inter ss exits) s.locals t.locals
    | some (.Break n) => match oEL n lt with
        | none => True
        | some (m,_,ns) => strong_locals_rel (option_lookup m) (sptree.domain ns) s.locals t.locals
    | some (.Continue n) => match oEL n lt with
        | none => True
        | some (m,ns,_) => strong_locals_rel (option_lookup m) (sptree.domain ns) s.locals t.locals
    | some _ => s.locals = t.locals
  let bpost (r : Option (wordSem.result α)) (s t : wordSem.state α C F) : Prop :=
    match r with
    | none => strong_locals_rel f (sptree.domain names) s.locals t.locals
    | some (.Break n) => match oEL n ((ss,names,exits)::lt) with
        | none => True
        | some (m,_,ns) => strong_locals_rel (option_lookup m) (sptree.domain ns) s.locals t.locals
    | some (.Continue n) => match oEL n ((ss,names,exits)::lt) with
        | none => True
        | some (m,ns,_) => strong_locals_rel (option_lookup m) (sptree.domain ns) s.locals t.locals
    | some _ => s.locals = t.locals
  have hcut (ns : HOL.num_set) (limit : Nat)
      (hi : HOL.INJ f (sptree.domain ns) HOL.UNIV)
      (hd : HOL.SUBSET (sptree.domain ns) (sptree.domain ss))
      (hb : HOL.EVERY (fun x => x < limit) (List.map Prod.fst (sptree.toAList ns)))
      (s t : wordSem.state α C F) (sl : HOL.num_map (word_loc α))
      (hr : strong_locals_rel f (sptree.domain ns) s.locals t.locals)
      (he : cut_env (ns,HOL.LN) s.locals = some sl) :
      ∃ tl, cut_env (apply_nummap_key f ns,HOL.LN) t.locals = some tl ∧
        ssa_locals_rel limit (sptree.inter ss ns) sl tl := by
    have he' : cut_names ns s.locals = some sl := by
      simpa only [Aux.M12PartJ.cut_env_single] using he
    obtain ⟨tl,ht,hdom,hrel,_,hsl⟩ := cut_names_lemma ns s.locals t.locals sl f ⟨hi,he',hr⟩
    refine ⟨tl,?_,?_,?_⟩
    · simpa only [Aux.M12PartJ.cut_env_single] using ht
    · intro x y hxy
      have hx' := (Aux.domain_iff _ _).mpr ⟨y,hxy⟩
      rw [Aux.M12PartA.domain_inter] at hx'
      have hx : sptree.domain ns x := hx'.2
      have hxy' : sptree.lookup x ss = some y := by
        obtain ⟨v,hv⟩ := (Aux.domain_iff _ _).mp hx
        simpa only [Aux.lookup_inter,hv] using hxy
      rw [hdom]
      exact ⟨x,by simp only [f,option_lookup,hxy',Option.getD_some],hsl.symm ▸ hx⟩
    · intro x v hv
      have hx : sptree.domain ns x := hsl ▸ (Aux.domain_iff _ _).mpr ⟨v,hv⟩
      obtain ⟨y,hy⟩ := (Aux.domain_iff _ _).mp (hd x hx)
      obtain ⟨nv,hnv⟩ := (Aux.domain_iff _ _).mp hx
      have hsx : sptree.lookup x (sptree.inter ss ns) = some y := by
        simp only [Aux.lookup_inter,hnv,hy]
      refine ⟨(Aux.domain_iff _ _).mpr ⟨y,hsx⟩,?_,?_⟩
      · simp only [hsx,Option.bind_some]
        simpa only [f,option_lookup,hy,Option.getD_some] using hrel x v hx hv
      · intro _
        exact (Aux.M12PartA.keys_every ns _).mp hb x hx
  have hbody : ∀ s t : wordSem.state α C F,
      word_state_eq_rel s t ∧ ssa_locals_rel na (sptree.inter ss names) s.locals t.locals →
      ∃ p, let q := evaluate (body,{s with permute := p})
        q.1 = some .Error ∨
        let z := evaluate (final,t)
        q.1 = z.1 ∧ word_state_eq_rel q.2 z.2 ∧ bpost q.1 q.2 z.2 := by
    rintro s t ⟨heq,hrel⟩
    have hlt' : lt_ok ((ss,names,exits)::lt) := by
      intro m ns es hmem
      rcases List.mem_cons.mp hmem with he | he
      · cases he
        exact ⟨hin.2,hout.2⟩
      · exact hlt m ns es he
    obtain ⟨p,hp⟩ := ih s t (sptree.inter ss names) na ((ss,names,exits)::lt)
      ⟨heq,hrel,ha,hvars,ssa_map_ok_inter na ss names hm,hlt'⟩
    rw [htrans] at hp
    generalize hq : evaluate (body,{s with permute := p}) = q at hp
    obtain ⟨r,u⟩ := q
    dsimp only at hp
    refine ⟨p,?_⟩
    rw [hq]
    rcases hp with herr | ⟨hr,heq,hrel⟩
    · exact Or.inl herr
    · generalize hz : evaluate (bp,t) = z at hr heq hrel
      obtain ⟨tr,v⟩ := z
      dsimp only at hr heq hrel
      subst tr
      apply Or.inr
      cases r with
      | none =>
        obtain ⟨w,hw,heqw,hrelw⟩ := evaluate_ssa_reconcile bn bs ss u.locals names v ⟨hrel,hin⟩
        have hfinal : evaluate (final,t) = (none,w) := by
          dsimp only [final]
          split
          next hb =>
            change back = wordLang.Skip at hb
            have hew : v = w := by
              change evaluate (back,v) = (none,w) at hw
              rw [hb,evaluate] at hw
              exact congrArg Prod.snd hw
            simpa only [hew] using hz
          next => rw [evaluate_seq_collapse bp back t v hz]; exact hw
        rw [hfinal]
        exact ⟨rfl,Aux.M12PartA.state_rel_trans heq heqw,hrelw⟩
      | some r =>
        have hfinal : evaluate (final,t) = (some r,v) := by
          dsimp only [final]
          split
          · exact hz
          · rw [evaluate,fix_clock_evaluate,hz]; rfl
        rw [hfinal]
        cases r <;> exact ⟨rfl,heq,hrel⟩
  let I := fun s t : wordSem.state α C F => word_state_eq_rel s t ∧
    strong_locals_rel f (sptree.domain names) s.locals t.locals
  let J := fun s t : wordSem.state α C F => word_state_eq_rel s t ∧
    ssa_locals_rel na (sptree.inter ss names) s.locals t.locals
  let R := fun r s t => word_state_eq_rel s t ∧ post r s t
  have hbprops := ssa_cc_trans_props bits body (sptree.inter ss names) na
    ((ss,names,exits)::lt) bp bs bn htrans ⟨ssa_map_ok_inter na ss names hm,ha⟩
  have hbout' : HOL.EVERY (fun x => x < bn) (List.map Prod.fst (sptree.toAList exits)) := by
    rw [Aux.M12PartA.keys_every] at hbout ⊢
    intro x hx
    exact Nat.lt_of_lt_of_le (hbout x hx) hbprops.1
  have hsim := Aux.M12PartJ.loop_simulation names exits
    (apply_nummap_key f names) (apply_nummap_key f exits) body final I J R
    (by
      rintro s t ⟨heq,hrel⟩
      refine ⟨?_,hrel⟩
      unfold word_state_eq_rel at heq ⊢
      dsimp only [dec_clock]
      grind only)
    (by
      rintro s t sl ⟨heq,hrel⟩ he
      obtain ⟨tl,ht,hr⟩ := hcut names na hin hdin hbin s t sl hrel he
      exact ⟨tl,ht,by simpa only [J,word_state_eq_rel] using And.intro heq hr⟩)
    (by
      intro s t hj
      obtain ⟨p,hp⟩ := hbody s t hj
      refine ⟨p,?_⟩
      generalize hq : evaluate (body,{s with permute := p}) = q at hp ⊢
      obtain ⟨r,u⟩ := q
      dsimp only at hp ⊢
      rcases hp with herr | ⟨hr,heq,hrel⟩
      · exact Or.inl herr
      · apply Or.inr
        generalize hz : evaluate (final,t) = z at hr heq hrel ⊢
        obtain ⟨tr,v⟩ := z
        dsimp only at hr heq hrel ⊢
        subst tr
        refine ⟨rfl,?_,?_,?_,?_,?_⟩
        · unfold word_state_eq_rel at heq
          exact heq.2.2.2.2.2.2.2.2.2.2.2.2.1.symm
        · intro hc
          refine ⟨heq,?_⟩
          cases r with
          | none => exact hrel
          | some r => cases r <;> simp only [cont_loop] at hc
                      next n => subst n; exact hrel
        · intro hbr sl hsl
          subst r
          obtain ⟨tl,ht,hl⟩ := hcut exits bn hout hdout hbout' u v sl hrel hsl
          exact ⟨tl,ht,by simpa only [R,post,word_state_eq_rel] using And.intro heq hl⟩
        · intro hc hbr
          refine ⟨heq,?_⟩
          cases r with
          | none => exact False.elim (hc trivial)
          | some r =>
            cases r <;> try exact hrel
            · rename_i n
              cases n with
              | zero => exact False.elim (hbr rfl)
              | succ n => simpa only [bpost,post,exit_loop,Nat.add_sub_cancel,oEL] using hrel
            · rename_i n
              cases n with
              | zero => exact False.elim (hc rfl)
              | succ n => simpa only [bpost,post,exit_loop,Nat.add_sub_cancel,oEL] using hrel
        · intro _ _
          constructor
          · unfold word_state_eq_rel at heq ⊢
            simp only [flush_state,if_true]
            grind only
          · simp [post,flush_state]) st cst ⟨hs,hl⟩
  dsimp only
  intro res' rcst heval
  obtain ⟨p,hp⟩ := hsim
  refine ⟨p,?_⟩
  change evaluate (.Loop (apply_nummap_key f names) final (apply_nummap_key f exits),cst) = _ at heval
  rw [heval] at hp
  exact hp
/- HOL4: domain ssa' ∩ domain (union x1 x2) = domain x1 ∪ domain x2 ∧ xx ∈ domain (union x1 x2) ⇒ xx ∈ domain ssa' -/
theorem ssa_cut_inter_lemma {α β : Type} (ssa' : HOL.num_map β) (x1 x2 : HOL.num_map α) (xx : Nat) : HOL.INTER (sptree.domain ssa') (sptree.domain (sptree.union x1 x2)) = HOL.UNION (sptree.domain x1) (sptree.domain x2) → xx ∈ sptree.domain (sptree.union x1 x2) → xx ∈ sptree.domain ssa' := by
  intro he hx
  rw [Aux.M12PartA.domain_union] at hx
  exact ((Iff.of_eq (congrFun he xx)).mpr hx).1
/- HOL4: ∀bits prog st cst ssa na lt. bits = dimindex (:'a) /\ word_state_eq_rel st cst /\ ssa_locals_rel na ssa st.locals cst.locals /\ is_alloc_var na /\ every_var bits (λx. x < na) prog /\ ssa_map_ok na ssa /\ lt_ok lt ⇒ ∃perm'. let (res,rst) = evaluate(prog,st with permute:=perm') in if res = SOME Error then T else let (prog',ssa',na') = ssa_cc_trans bits prog ssa na lt; let (res',rcst) = evaluate(prog',cst) in res = res' /\ word_state_eq_rel rst rcst /\ case res of NONE => ssa_locals_rel na' ssa' rst.locals rcst.locals | SOME (Break n) => (case LLOOKUP lt n of NONE => T | SOME (tgt_ssa,_,exit_names) => strong_locals_rel (option_lookup tgt_ssa) (domain exit_names) rst.locals rcst.locals) | SOME (Continue n') => (case LLOOKUP lt n' of NONE => T | SOME (tgt_ssa,names,_) => strong_locals_rel (option_lookup tgt_ssa) (domain names) rst.locals rcst.locals) | SOME _ => rst.locals = rcst.locals -/
theorem ssa_cc_trans_correct {α C F : Type} : ∀ (bits : Nat) (prog : wordLang.prog) (st : wordSem.state α C F) (cst : wordSem.state α C F) (ssa : HOL.num_map Nat) (na : Nat) (lt : List (HOL.num_map Nat × HOL.num_map Unit × HOL.num_map Unit)),
  bits = HOL.dimindex α ∧ word_state_eq_rel st cst ∧ ssa_locals_rel na ssa st.locals cst.locals ∧ is_alloc_var na ∧ every_var bits (fun x => x < na) prog ∧ ssa_map_ok na ssa ∧ lt_ok lt →
  ∃ perm' : Nat → Nat → Nat,
    let q := evaluate (prog, {st with permute := perm'})
    if q.1 = some .Error then True else
      let tr := ssa_cc_trans bits prog ssa na lt
      let q' := evaluate (tr.1, cst)
      q.1 = q'.1 ∧ word_state_eq_rel q.2 q'.2 ∧
      match q.1 with
      | none => ssa_locals_rel tr.2.2 tr.2.1 q.2.locals q'.2.locals
      | some (.Break n) => match oEL n lt with
        | none => True
        | some (tgt_ssa, _, exit_names) => strong_locals_rel (option_lookup tgt_ssa) (sptree.domain exit_names) q.2.locals q'.2.locals
      | some (.Continue n) => match oEL n lt with
        | none => True
        | some (tgt_ssa, names, _) => strong_locals_rel (option_lookup tgt_ssa) (sptree.domain names) q.2.locals q'.2.locals
      | some _ => q.2.locals = q'.2.locals := by
  set_option pp.structureInstances false in
  rintro bits prog st cst ssa na lt ⟨hb,hw,hl,ha,hv,hm,hlt⟩
  have K : Aux.M12PartJ.Facts α C F :=
    { exp := ssa_cc_trans_exp_correct
      list := ssa_locals_rel_list_next_var_rename
      list1 := list_next_var_rename_lemma_1
      list2 := list_next_var_rename_lemma_2'
      inj := Aux.M12PartA.rename_injective
      list_props := list_next_var_rename_props
      move := Aux.M12PartA.rename_move_preserve
      force := ssa_locals_rel_force_rename
      recon := fun na cur tgt s ns cst => evaluate_ssa_reconcile na cur tgt s ns cst
      props := ssa_cc_trans_props
      fixp := fix_inconsistencies_props
      fixL := fix_inconsistencies_correctL
      fixR := fix_inconsistencies_correctR
      cutenv := fun names s t x f => cut_env_lemma names s t x f
      cutenvs := fun n1 n2 s t x1 x2 f => cut_envs_lemma n1 n2 s t x1 x2 f
      push := fun st cst x y x' y' f b b' tperm => push_env_s_val_eq st cst x y x' y' f b b' tperm }
  have hmono : ∀ (p : wordLang.prog) (m n : Nat), m ≤ n →
      every_var bits (fun x => x < m) p → every_var bits (fun x => x < n) p :=
    fun p m n hmn hp => Aux.M12PartA.every_vars_mono bits p _ _ hp (fun _ hx => Nat.lt_of_lt_of_le hx hmn)
  have hloop : ∀ names body exits, Aux.M12PartJ.Good α C F bits body →
      Aux.M12PartJ.Good α C F bits (.Loop names body exits) := by
    intro names body exits hbody ssa na lt hm ha hv hlt st l p0 hl
    obtain ⟨v1,v2,v3⟩ := hv
    generalize hs : loop_setup names exits ssa na = q
    obtain ⟨sp,sr,nr⟩ := q
    obtain ⟨rcst,e1,w1,r1,b1,b2,b3,hd,i1,i2,hdm⟩ := loop_setup_correct st {st with locals := l, permute := p0}
      ssa na names exits sp sr nr ⟨Aux.M12PartJ.wrel_with st l p0,hl,hm,ha,hs⟩
    have hd1 : HOL.SUBSET (sptree.domain names) (sptree.domain sr) := by
      intro x hx
      rw [hd,Aux.M12PartA.domain_union]
      exact Or.inr (Or.inl hx)
    have hd2 : HOL.SUBSET (sptree.domain exits) (sptree.domain sr) := by
      intro x hx
      rw [hd,Aux.M12PartA.domain_union]
      exact Or.inr (Or.inr hx)
    have hbd : ∀ ls : List Nat, HOL.EVERY (fun x => x < na) ls → HOL.EVERY (fun x => x < nr) ls := by
      intro ls h
      simp only [Aux.EVERY_iff] at h ⊢
      exact fun x hx => Nat.lt_of_lt_of_le (h x hx) b1
    let tb := ssa_cc_trans bits body (sptree.inter sr names) nr ((sr,names,exits)::lt)
    have h := ssa_cc_trans_Loop_helper bits st rcst sr nr names body exits lt tb.1 tb.2.1 tb.2.2
      ⟨w1,fun x v _ hx => Aux.M12PartJ.slr_get r1 hx,fun x hx => hdm x (hd1 x hx),b3,b2,hmono _ _ _ b1 v2,
        ⟨fun _ _ => trivial,i1⟩,⟨fun _ _ => trivial,i2⟩,hd1,hd2,hbd _ v1,hbd _ v3,hlt,rfl,
        by
          rintro st' cst' ssa'' na'' lt' ⟨g1,g2,g3,g4,g5,g6⟩
          exact Aux.M12PartJ.good_run hbody st' cst' ssa'' na'' lt' g1 g2 g5 g3 g4 g6⟩ _ _ rfl
    have htr : ssa_cc_trans bits (.Loop names body exits) ssa na lt =
        (.Seq sp (.Loop (apply_nummap_key (option_lookup sr) names)
          (if ssa_reconcile tb.2.1 sr names = .Skip then tb.1 else .Seq tb.1 (ssa_reconcile tb.2.1 sr names))
          (apply_nummap_key (option_lookup sr) exits)),sptree.inter sr exits,tb.2.2) := by
      simp only [ssa_cc_trans,hs]
      rfl
    rw [htr]
    apply Aux.M12PartJ.ssim_of_run
    rw [evaluate_seq_collapse _ _ _ _ e1]
    exact h
  obtain ⟨perm,h⟩ := Aux.M12PartJ.good_run (Aux.M12PartJ.ssa_main K bits hb hmono hloop _ prog (Nat.le_refl _))
    st cst ssa na lt hw hl hm ha hv hlt
  refine ⟨perm,?_⟩
  dsimp only
  split
  next => trivial
  next he => exact h.resolve_left he
/- HOL4: is_alloc_var lim ∧ domain st.locals = set (even_list n) ⇒ let (mov,ssa,na) = setup_ssa bits n lim (prog:wordLang$prog) in let (res,cst) = evaluate(mov,st) in res = NONE ∧ word_state_eq_rel st cst ∧ ssa_map_ok na ssa ∧ ssa_locals_rel na ssa st.locals cst.locals ∧ is_alloc_var na ∧ lim ≤ na -/
theorem setup_ssa_props {α C F : Type} (bits n lim : Nat) (prog : wordLang.prog) (st : wordSem.state α C F) : is_alloc_var lim ∧ sptree.domain st.locals = HOL.LIST_TO_SET (even_list n) → let q := setup_ssa bits n lim prog; (evaluate (q.1,st)).1 = none ∧ word_state_eq_rel st (evaluate (q.1,st)).2 ∧ ssa_map_ok q.2.2 q.2.1 ∧ ssa_locals_rel q.2.2 q.2.1 st.locals (evaluate (q.1,st)).2.locals ∧ is_alloc_var q.2.2 ∧ lim ≤ q.2.2 := by
  rintro ⟨ha,hdom⟩
  let args := even_list n
  change sptree.domain st.locals = HOL.LIST_TO_SET args at hdom
  have hargs : HOL.ALL_DISTINCT args := by
    apply (Aux.ALL_DISTINCT_iff _).mpr
    change (HOL.GENLIST (fun x => 2*x) n).Nodup
    rw [Aux.GENLIST_eq]
    exact Aux.M12PartA.map_nodup _ _ List.nodup_range (by intro a ha b hb he; omega)
  generalize hq : list_next_var_rename args HOL.LN lim = q
  obtain ⟨ys,ss,nn⟩ := q
  have hq' : list_next_var_rename (even_list n) HOL.LN lim = (ys,ss,nn) := hq
  have hshape := list_next_var_rename_lemma_1 args HOL.LN lim ys ss nn hq
  have hmaps := list_next_var_rename_lemma_2' args HOL.LN lim ys ss nn hq hargs
  have hprops := list_next_var_rename_props args HOL.LN lim ys ss nn hq
    ⟨Or.inl ha,by intro x y hy; simp [sptree.lookup] at hy⟩
  have hdss : sptree.domain ss = HOL.LIST_TO_SET args := by
    rw [hmaps.2.1]
    funext k
    apply propext
    simp [HOL.UNION,sptree.domain,HOL.EMPTY]
  let f := option_lookup ss
  let moves := args.map (fun x => (f x,x))
  have hdest : moves.map Prod.fst = ys := by
    simpa only [moves,List.map_map,Function.comp_def,f,option_lookup] using hmaps.1.symm
  have hsource : moves.map Prod.snd = args := by
    simp [moves,Function.comp_def]
  have hzip : List.zip ys args = moves := by
    rw [hmaps.1]
    simpa only [List.map_id_fun] using Aux.M12PartA.zip_maps args f id
  obtain ⟨vals,hread,hvals⟩ := get_vars_eq args st (by intro k hk; exact hdom ▸ hk)
  have hvm : vals = moves.map (fun p => (sptree.lookup p.2 st.locals).getD (HOL.ARB : word_loc α)) := by
    rw [← hsource,List.map_map] at hvals
    exact hvals
  have hds : (moves.map Prod.fst).Nodup := hdest ▸ (Aux.ALL_DISTINCT_iff _).mp hshape.1
  have heval : evaluate ((setup_ssa bits n lim prog).1,st) = (none,set_vars ys vals st) := by
    simp only [setup_ssa]
    change evaluate (.Move 1 (List.zip (list_next_var_rename args HOL.LN lim).1 args),st) = _
    rw [hq,hzip,evaluate,if_pos ((Aux.ALL_DISTINCT_iff _).mpr hds),hsource,hread,hdest]
  have hcopy : ∀ x, List.Mem x args → sptree.lookup (f x) (sptree.alist_insert ys vals st.locals) = sptree.lookup x st.locals := by
    intro x hx
    obtain ⟨v,hv⟩ := (Aux.domain_iff st.locals x).mp (by rw [hdom]; exact hx)
    rw [← hdest,hvm]
    have hc := Aux.M12PartA.copy_lookup moves st.locals st.locals
      (HOL.ARB : word_loc α) hds (f x) x (List.mem_map.mpr ⟨x,hx,rfl⟩)
    simpa only [hv,Option.getD_some] using hc
  have hrel : ssa_locals_rel nn ss st.locals (sptree.alist_insert ys vals st.locals) := by
    constructor
    · intro x y hxy
      have hx : List.Mem x args := by
        change HOL.LIST_TO_SET args x
        rw [← hdss]
        exact (Aux.domain_iff _ _).mpr ⟨y,hxy⟩
      obtain ⟨v,hv⟩ := (Aux.domain_iff st.locals x).mp (by rw [hdom]; exact hx)
      have hfx : f x = y := by simp only [f,option_lookup,hxy,Option.getD_some]
      exact (Aux.domain_iff _ _).mpr ⟨v,by simpa only [hfx,hv] using hcopy x hx⟩
    · intro x v hv
      have hx : List.Mem x args := by
        change HOL.LIST_TO_SET args x
        rw [← hdom]
        exact (Aux.domain_iff _ _).mpr ⟨v,hv⟩
      have hd : sptree.domain ss x := hdss ▸ hx
      obtain ⟨y,hxy⟩ := (Aux.domain_iff _ _).mp hd
      refine ⟨hd,?_,?_⟩
      · have hc := (hcopy x hx).trans hv
        simpa only [f,option_lookup,hxy,Option.bind_some,Option.getD_some] using hc
      · intro hxalloc
        change x ∈ HOL.GENLIST (fun x => 2*x) n at hx
        rw [Aux.GENLIST_eq] at hx
        obtain ⟨i,_,hi⟩ := List.mem_map.mp hx
        unfold is_alloc_var at hxalloc
        omega
  dsimp only
  rw [heval]
  simp only [setup_ssa,hq',set_vars]
  exact ⟨True.intro,by simp [word_state_eq_rel],hprops.2.2.2,hrel,hprops.2.1 ha,hprops.1⟩
/- HOL4: ∀exp. every_var_exp (λx. x ≤ max_var_exp exp) exp -/
theorem max_var_exp_max : ∀ exp, every_var_exp (fun x => x ≤ max_var_exp exp) exp := by
  intro e
  induction e using wordLang.exp.rec
    (motive_2 := fun es => ∀ e ∈ es, every_var_exp (fun x => x ≤ wordLang.Aux.max_var_exps es) e) with
  | Const w => simp [every_var_exp]
  | Var n => simp [every_var_exp, max_var_exp]
  | Lookup n => simp [every_var_exp]
  | Load e ih => simpa only [every_var_exp, max_var_exp] using ih
  | Op op es ih => simpa only [every_var_exp, max_var_exp] using ih
  | Shift sh e f ihe ihf =>
      simp only [every_var_exp, max_var_exp, Aux.M12PartA.max_eq]
      exact ⟨Aux.M12PartA.every_exp_mono e _ _ ihe (fun _ h => Nat.le_trans h (Nat.le_max_left _ _)),
        Aux.M12PartA.every_exp_mono f _ _ ihf (fun _ h => Nat.le_trans h (Nat.le_max_right _ _))⟩
  | nil e he => cases he
  | cons e es ihe ihes x hx =>
      rcases List.mem_cons.mp hx with rfl | hx
      · apply Aux.M12PartA.every_exp_mono x _ _ ihe
        intro n hn
        simpa only [wordLang.Aux.max_var_exps, Aux.M12PartA.max_eq] using Nat.le_trans hn (Nat.le_max_left (max_var_exp x) (wordLang.Aux.max_var_exps es))
      · apply Aux.M12PartA.every_exp_mono x _ _ (ihes x hx)
        intro n hn
        simpa only [wordLang.Aux.max_var_exps, Aux.M12PartA.max_eq] using Nat.le_trans hn (Nat.le_max_right (max_var_exp e) (wordLang.Aux.max_var_exps es))
/- HOL4: ∀inst. every_var_inst bits (λx. x ≤ max_var_inst bits inst) inst -/
theorem max_var_inst_max : ∀ inst, every_var_inst bits (fun x => x ≤ max_var_inst bits inst) inst := by
  intro i
  cases i with
  | Skip => trivial
  | Const r w => simp [every_var_inst, max_var_inst]
  | Arith a =>
      cases a with
      | Binop op a b ri | Shift op a b ri => cases ri <;> simp [every_var_inst, every_var_imm, max_var_inst, Aux.M12PartA.max3_eq, Aux.M12PartA.max_eq] <;> omega
      | _ => simp [every_var_inst, max_var_inst, Aux.M12PartA.max3_eq, Aux.M12PartA.max_eq] <;> omega
  | Mem m r a => cases a; cases m <;> simp [every_var_inst, max_var_inst, Aux.M12PartA.max_eq, Nat.le_max_left, Nat.le_max_right]
  | FP fp => cases fp <;> simp [every_var_inst, max_var_inst, Aux.M12PartA.max_eq] <;> (try split) <;> omega
/- HOL4: ∀x y z. max3 x y z = MAX x (MAX y z) -/
theorem max3_eq : ∀ (x y z : Nat), misc.max3 x y z = max x (max y z) := by
  intro x y z
  unfold misc.max3
  split <;> split <;> omega
/- HOL4: ∀bits prog. every_var bits (λx. x ≤ max_var bits prog) prog -/
theorem _root_.Aux.M12PartA.max_bound (bits : Nat) (prog : wordLang.prog) (n : Nat)
    (hm : max_var bits prog ≤ n) : every_var bits (fun x => x ≤ n) prog := by
  have hlist (ls : List Nat) (h : HOL.MAX_LIST ls ≤ n) : HOL.EVERY (fun x => x ≤ n) ls :=
    (Aux.M12PartA.max_list_bound ls n).mp h
  have hnames (ns : wordLang.cutsets) (h : cutsets_max ns ≤ n) : every_name (fun x => x ≤ n) ns := by
    simp only [cutsets_max,Aux.M12PartA.max_eq,Nat.max_le] at h
    exact ⟨hlist _ h.1,hlist _ h.2⟩
  have he (e : wordLang.exp) (h : max_var_exp e ≤ n) : every_var_exp (fun x => x ≤ n) e :=
    Aux.M12PartA.every_exp_mono e _ _ (max_var_exp_max e) (fun _ hx => Nat.le_trans hx h)
  have hi (i : asm.inst) (h : max_var_inst bits i ≤ n) : every_var_inst bits (fun x => x ≤ n) i :=
    Aux.M12PartA.every_inst_mono bits i _ _ (max_var_inst_max i) (fun _ hx => Nat.le_trans hx h)
  cases prog with
  | MustTerminate p => exact Aux.M12PartA.max_bound bits p n hm
  | Seq p q =>
      simp only [max_var,Aux.M12PartA.max_eq,Nat.max_le] at hm
      exact ⟨Aux.M12PartA.max_bound bits p n hm.1,Aux.M12PartA.max_bound bits q n hm.2⟩
  | If c r ri p q =>
      cases ri <;> simp only [max_var,Aux.M12PartA.max_eq,Aux.M12PartA.max3_eq,Nat.max_le] at hm
      · exact ⟨hm.1.2,hm.1.1,Aux.M12PartA.max_bound bits p n hm.2.1,Aux.M12PartA.max_bound bits q n hm.2.2⟩
      · exact ⟨hm.1,trivial,Aux.M12PartA.max_bound bits p n hm.2.1,Aux.M12PartA.max_bound bits q n hm.2.2⟩
  | Loop ns p es =>
      simp only [max_var,Aux.M12PartA.max3_eq,Nat.max_le] at hm
      exact ⟨hlist _ hm.1,Aux.M12PartA.max_bound bits p n hm.2.1,hlist _ hm.2.2⟩
  | Call ret dest args handler =>
      cases hret : ret with
      | none =>
          simp only [hret,max_var] at hm
          exact ⟨hlist args hm,trivial⟩
      | some ret =>
          simp only [hret] at hm
          obtain ⟨vs,ns,p,a,b⟩ := ret
          cases hhandler : handler with
          | none =>
              simp only [hhandler,max_var,Aux.M12PartA.max_eq,Aux.M12PartA.max3_eq,Nat.max_le] at hm
              exact ⟨hlist args hm.2.1.1,hlist vs hm.1,hnames ns hm.2.1.2,
                Aux.M12PartA.max_bound bits p n hm.2.2,trivial⟩
          | some handler =>
              simp only [hhandler] at hm
              obtain ⟨v,q,c,d⟩ := handler
              simp only [max_var,Aux.M12PartA.max_eq,Aux.M12PartA.max3_eq,Nat.max_le] at hm
              exact ⟨hlist args hm.2.1.2.1.1,hlist vs hm.2.1.1,hnames ns hm.2.1.2.1.2,
                Aux.M12PartA.max_bound bits p n hm.2.1.2.2,hm.1,
                Aux.M12PartA.max_bound bits q n hm.2.2⟩
  | Move pri ls =>
      have h := hlist (ls.map Prod.fst ++ ls.map Prod.snd) hm
      simp only [every_var,HOL.MAP,Aux.EVERY_iff] at h ⊢
      exact ⟨fun x hx => h x (List.mem_append_left _ hx),fun x hx => h x (List.mem_append_right _ hx)⟩
  | Return r rs =>
      have h := hlist (r :: rs) hm
      simpa [every_var,Aux.EVERY_iff] using h
  | _ =>
      simp only [max_var,Aux.M12PartA.max_eq,HOL.MAX_LIST,Nat.max_le] at hm
      simp only [every_var]
      all_goals first | trivial | grind only
termination_by structural prog

theorem max_var_max : ∀ bits prog, every_var bits (fun x => x ≤ max_var bits prog) prog := by
  intro bits prog
  exact Aux.M12PartA.max_bound bits prog _ (Nat.le_refl _)
/- HOL4: limit_var bits prog = lim ⇒ is_alloc_var lim /\ every_var bits (λx. x < lim) prog -/
theorem limit_var_props (bits : Nat) (prog : wordLang.prog) (lim : Nat) : limit_var bits prog = lim → is_alloc_var lim ∧ every_var bits (fun x => x < lim) prog := by
  intro hlim
  subst lim
  constructor
  · unfold limit_var is_alloc_var
    dsimp only
    omega
  · apply Aux.M12PartA.every_vars_mono bits prog _ _ (max_var_max bits prog)
    intro x hx
    unfold limit_var
    dsimp only
    omega
/- HOL4: ∀bits prog st n. bits = dimindex (:'a) /\ domain st.locals = set (even_list n) ⇒ ∃perm'. let (res,rst) = evaluate(prog,st with permute:=perm') in if res = SOME Error then T else let (res',rcst) = evaluate(full_ssa_cc_trans bits n prog,st) in res = res' /\ word_state_eq_rel rst rcst /\ case res of NONE => T | SOME (Break _) => T | SOME (Continue _) => T | SOME _ => rst.locals = rcst.locals -/
theorem full_ssa_cc_trans_correct {α C F : Type} : ∀ (bits : Nat) (prog : wordLang.prog) (st : wordSem.state α C F) (n : Nat),
  bits = HOL.dimindex α ∧ sptree.domain st.locals = HOL.LIST_TO_SET (even_list n) →
  ∃ perm' : Nat → Nat → Nat,
    let q := evaluate (prog, {st with permute := perm'})
    if q.1 = some .Error then True else
      let q' := evaluate (full_ssa_cc_trans bits n prog, st)
      q.1 = q'.1 ∧ word_state_eq_rel q.2 q'.2 ∧
      match q.1 with
      | none => True
      | some (.Break _) => True
      | some (.Continue _) => True
      | some _ => q.2.locals = q'.2.locals := by
  rintro bits prog st n ⟨hb,hd⟩
  have hl := limit_var_props bits prog (limit_var bits prog) rfl
  have hp := setup_ssa_props bits n (limit_var bits prog) prog st ⟨hl.1,hd⟩
  unfold full_ssa_cc_trans
  dsimp only
  generalize hs : setup_ssa bits n (limit_var bits prog) prog = setup at hp ⊢
  obtain ⟨mov,ssa,na⟩ := setup
  dsimp only at hp ⊢
  rcases hp with ⟨hnone,hw,hmap,hrel,halloc,hbound⟩
  have hv := Aux.M12PartA.every_vars_mono bits prog _ (fun x => x < na) hl.2
    (fun x hx => Nat.lt_of_lt_of_le hx hbound)
  obtain ⟨perm,ht⟩ := ssa_cc_trans_correct bits prog st (evaluate (mov,st)).2 ssa na []
    ⟨hb,hw,hrel,halloc,hv,hmap,by simp [lt_ok,HOL.EVERY]⟩
  refine ⟨perm,?_⟩
  have he : evaluate (mov,st) = (none,(evaluate (mov,st)).2) := Prod.ext hnone rfl
  rw [evaluate_seq_collapse mov (ssa_cc_trans bits prog ssa na []).1 st _ he]
  dsimp only at ht ⊢
  split
  · trivial
  next herr =>
    rw [if_neg herr] at ht
    refine ⟨ht.1,ht.2.1,?_⟩
    cases hr : (evaluate (prog,{st with permute := perm})).1 with
    | none => trivial
    | some r => cases r <;> first | trivial | simpa only [hr] using ht.2.2
/- HOL4: ∀ls ssaL ssaR na. let (a,b,c,d,e) = fake_moves prio ls ssaL ssaR na in every_stack_var is_stack_var a /\ every_stack_var is_stack_var b /\ call_arg_convention a /\ call_arg_convention b -/
theorem fake_moves_conventions (ls : List Nat) (ssaL ssaR : HOL.num_map Nat) (na : Nat) (prio : Option (Sum Unit Unit)) :
  let q := fake_moves prio ls ssaL ssaR na; every_stack_var is_stack_var q.1 ∧ every_stack_var is_stack_var q.2.1 ∧ call_arg_convention q.1 ∧ call_arg_convention q.2.1 := by
  induction ls with
  | nil => simp [fake_moves, every_stack_var, call_arg_convention]
  | cons x xs ih =>
      simp only [fake_moves]
      generalize hq : fake_moves prio xs ssaL ssaR na = q at *
      obtain ⟨l,r,n,sl,sr⟩ := q
      cases hl : sptree.lookup x sl <;> cases hr : sptree.lookup x sr <;>
        simpa [every_stack_var, call_arg_convention, fake_move, inst_arg_convention] using ih
/- HOL4: ∀ssaL ssaR na prio. let (a,b,c,d) = fix_inconsistencies prio ssaL ssaR na in every_stack_var is_stack_var a /\ every_stack_var is_stack_var b /\ call_arg_convention a /\ call_arg_convention b -/
theorem fix_inconsistencies_conventions (ssaL ssaR : HOL.num_map Nat) (na : Nat) (prio : Option (Sum Unit Unit)) :
  let q := fix_inconsistencies prio ssaL ssaR na; every_stack_var is_stack_var q.1 ∧ every_stack_var is_stack_var q.2.1 ∧ call_arg_convention q.1 ∧ call_arg_convention q.2.1 := by
  unfold fix_inconsistencies
  dsimp only
  generalize hm : merge_moves ((sptree.toAList (sptree.union ssaL ssaR)).map Prod.fst) ssaL ssaR na = m
  obtain ⟨lm,rm,n,sl,sr⟩ := m
  have hi := fake_moves_conventions ((sptree.toAList (sptree.union ssaL ssaR)).map Prod.fst) sl sr n prio
  simpa only [every_stack_var, call_arg_convention, true_and] using hi
/- HOL4: every_name P t ⇔ EVERY P (MAP FST (toAList (union (FST t) (SND t)))) -/
theorem every_name_def2 : every_name P t ↔ EVERY P (List.map Prod.fst (sptree.toAList (sptree.union t.1 t.2))) := by
  simp only [every_name, HOL.MAP, Aux.M12PartA.keys_every, Aux.M12PartA.domain_union, HOL.UNION]
  constructor
  · rintro ⟨h₁, h₂⟩ n (hn | hn)
    · exact h₁ n hn
    · exact h₂ n hn
  · intro h
    exact ⟨fun n hn => h n (Or.inl hn), fun n hn => h n (Or.inr hn)⟩
/- HOL4: domain (union (FST (apply_nummaps_key f p)) (SND (apply_nummaps_key f p))) = domain (apply_nummap_key f (union (FST p) (SND p))) -/
theorem union_apply_nummaps_key {α : Type} (f : Nat → Nat) (p : HOL.num_map α × HOL.num_map α) :
  sptree.domain (sptree.union (apply_nummaps_key f p).1 (apply_nummaps_key f p).2) = sptree.domain (apply_nummap_key f (sptree.union p.1 p.2)) := by
  simp only [apply_nummaps_key, Aux.M12PartA.domain_union, apply_nummap_key_domain]
  funext k
  apply propext
  simp [HOL.UNION, HOL.IMAGE, and_or_left, exists_or]
/- HOL4: ∀ls. pre_alloc_conventions (FOLDR Seq Skip (MAP (λr. fake_move r) ls)) -/
theorem fake_seq_pre_alloc_conventions (ls : List Nat) : pre_alloc_conventions (HOL.FOLDR wordLang.Seq wordLang.Skip (List.map fake_move ls)) := by
  induction ls with
  | nil => simp [HOL.FOLDR, pre_alloc_conventions, every_stack_var, call_arg_convention]
  | cons n ns ih => simpa [HOL.FOLDR, pre_alloc_conventions, fake_move, every_stack_var, call_arg_convention, inst_arg_convention] using ih
/- HOL4: ∀ls. every_inst distinct_tar_reg (FOLDR Seq Skip (MAP (λr. fake_move r) ls)) -/
theorem fake_seq_every_inst_distinct_tar_reg (ls : List Nat) : every_inst distinct_tar_reg (HOL.FOLDR wordLang.Seq wordLang.Skip (List.map fake_move ls)) := by
  induction ls with
  | nil => simp [HOL.FOLDR, every_inst]
  | cons n ns ih => simpa [HOL.FOLDR, fake_move, every_inst, distinct_tar_reg] using ih
/- HOL4: ∀c ls. full_inst_ok_less c (FOLDR Seq Skip (MAP (λr. fake_move r) ls)) -/
theorem fake_seq_full_inst_ok_less (c : asm.asm_config) (ls : List Nat) : full_inst_ok_less c (HOL.FOLDR wordLang.Seq wordLang.Skip (List.map fake_move ls)) := by
  induction ls with
  | nil => simp [HOL.FOLDR, full_inst_ok_less]
  | cons n ns ih => simpa [HOL.FOLDR, fake_move, full_inst_ok_less, inst_ok_less] using ih
/- HOL4: loop_setup names exit_names ssa na = (setup_prog,ssa_refreshed,na_refreshed) ⇒ pre_alloc_conventions setup_prog -/
theorem loop_setup_pre_alloc_conventions (names exit_names : HOL.num_map Unit) (ssa : HOL.num_map Nat) (na : Nat) (setup_prog : wordLang.prog) (ssa_refreshed : HOL.num_map Nat) (na_refreshed : Nat) : loop_setup names exit_names ssa na = (setup_prog,ssa_refreshed,na_refreshed) → pre_alloc_conventions setup_prog := by
  intro he
  unfold loop_setup list_next_var_rename_move at he
  dsimp only at he
  cases he
  simpa only [pre_alloc_conventions, every_stack_var, call_arg_convention, and_true] using fake_seq_pre_alloc_conventions _
/- HOL4: loop_setup names exit_names ssa na = (...) /\ ssa_map_ok na ssa /\ is_alloc_var na ⇒ is_alloc_var na_refreshed /\ ssa_map_ok na_refreshed ssa_refreshed /\ na ≤ na_refreshed -/
theorem loop_setup_props_local (names exit_names : HOL.num_map Unit) (ssa : HOL.num_map Nat) (na : Nat) (setup_prog : wordLang.prog) (ssa_refreshed : HOL.num_map Nat) (na_refreshed : Nat) : loop_setup names exit_names ssa na = (setup_prog,ssa_refreshed,na_refreshed) ∧ ssa_map_ok na ssa ∧ is_alloc_var na → is_alloc_var na_refreshed ∧ ssa_map_ok na_refreshed ssa_refreshed ∧ na ≤ na_refreshed := by
  rintro ⟨he,hm,ha⟩
  unfold loop_setup at he
  dsimp only at he
  generalize hq : list_next_var_rename _ ssa na = q at he
  obtain ⟨ys,ss,nn⟩ := q
  have hi := list_next_var_rename_props _ ssa na ys ss nn hq ⟨Or.inl ha,hm⟩
  generalize hr : list_next_var_rename_move _ _ _ = r at he
  obtain ⟨p,ss',nn'⟩ := r
  have hj := list_next_var_rename_move_props _ ss nn p ss' nn' hr ⟨Or.inl (hi.2.1 ha),hi.2.2.2⟩
  cases he
  exact ⟨hj.2.1 (hi.2.1 ha),hj.2.2.2,Nat.le_trans hi.1 hj.1⟩
/- HOL4: loop_setup names exit_names ssa na = (...) ⇒ every_inst distinct_tar_reg setup_prog -/
theorem loop_setup_every_inst_distinct_tar_reg (names exit_names : HOL.num_map Unit) (ssa : HOL.num_map Nat) (na : Nat) (setup_prog : wordLang.prog) (ssa_refreshed : HOL.num_map Nat) (na_refreshed : Nat) : loop_setup names exit_names ssa na = (setup_prog,ssa_refreshed,na_refreshed) → every_inst distinct_tar_reg setup_prog := by
  intro he
  unfold loop_setup list_next_var_rename_move at he
  dsimp only at he
  cases he
  simpa only [every_inst, and_true] using fake_seq_every_inst_distinct_tar_reg _
/- HOL4: loop_setup names exit_names ssa na = (...) ⇒ full_inst_ok_less c setup_prog -/
theorem loop_setup_full_inst_ok_less (names exit_names : HOL.num_map Unit) (ssa : HOL.num_map Nat) (na : Nat) (setup_prog : wordLang.prog) (ssa_refreshed : HOL.num_map Nat) (na_refreshed : Nat) (c : asm.asm_config) : loop_setup names exit_names ssa na = (setup_prog,ssa_refreshed,na_refreshed) → full_inst_ok_less c setup_prog := by
  intro he
  unfold loop_setup list_next_var_rename_move at he
  dsimp only at he
  cases he
  simpa only [full_inst_ok_less, and_true] using fake_seq_full_inst_ok_less c _
theorem _root_.Aux.M12PartA.inst_pre_conventions (bits : Nat) (i : asm.inst)
    (ssa : HOL.num_map Nat) (na : Nat) :
    pre_alloc_conventions (ssa_cc_trans_inst bits i ssa na).1 := by
  cases i
  case' Arith ar =>
    cases ar
    case' Binop op r1 r2 ri => cases ri
    case' Shift sh r1 r2 ri => cases ri
  case' Mem m r a => cases m <;> cases a
  case' FP fp => cases fp
  all_goals simp [ssa_cc_trans_inst,next_var_rename,pre_alloc_conventions,
    every_stack_var,call_arg_convention,inst_arg_convention]
  all_goals split <;> simp_all [every_stack_var,call_arg_convention,inst_arg_convention]
  all_goals split <;> simp_all [every_stack_var,call_arg_convention,inst_arg_convention]

theorem _root_.Aux.M12PartA.rename_move_pre (ls : List Nat) (ssa : HOL.num_map Nat)
    (na : Nat) (p : wordLang.prog) (ss : HOL.num_map Nat) (nn : Nat)
    (he : list_next_var_rename_move ssa na ls = (p,ss,nn)) :
    every_stack_var is_stack_var p ∧ call_arg_convention p := by
  unfold list_next_var_rename_move at he
  generalize hq : list_next_var_rename ls ssa na = q at he
  obtain ⟨ys,st,nt⟩ := q
  cases he
  trivial

theorem _root_.Aux.M12PartA.reconcile_pre (ssa tgt : HOL.num_map Nat) (ns : HOL.num_map Unit) :
    every_stack_var is_stack_var (ssa_reconcile ssa tgt ns) ∧
    call_arg_convention (ssa_reconcile ssa tgt ns) := by
  unfold ssa_reconcile
  dsimp only
  split <;> trivial

theorem _root_.Aux.M12PartA.index_genlist {α : Type} (ls : List α) (f : Nat → Nat) :
    ls.mapIdx (fun i _ => f i) = HOL.GENLIST f ls.length := by
  apply List.ext_getElem <;> simp [Aux.GENLIST_eq]

theorem _root_.Aux.M12PartA.index_double {α : Type} (ls : List α) :
    ls.mapIdx (fun i _ => 2*i) = HOL.GENLIST (fun i => 2*i) ls.length :=
  Aux.M12PartA.index_genlist ls _

theorem _root_.Aux.M12PartA.index_double_succ {α : Type} (ls : List α) :
    ls.mapIdx (fun i _ => 2*(i+1)) = HOL.GENLIST (fun i => 2*(i+1)) ls.length :=
  Aux.M12PartA.index_genlist ls _

theorem _root_.Aux.M12PartA.index_double_add {α : Type} (ls : List α) :
    ls.mapIdx (fun i _ => 2*i+2) = HOL.GENLIST (fun i => 2*i+2) ls.length :=
  Aux.M12PartA.index_genlist ls _

theorem _root_.Aux.M12PartA.renamed_stack_cutsets (cuts : wordLang.cutsets)
    (ssa : HOL.num_map Nat) (na : Nat) (p : wordLang.prog) (ss : HOL.num_map Nat) (nn : Nat)
    (he : list_next_var_rename_move ssa (na+2)
      ((sptree.toAList (sptree.union cuts.1 cuts.2)).map Prod.fst) = (p,ss,nn))
    (ha : is_alloc_var na) : every_name is_stack_var (apply_nummaps_key (option_lookup ss) cuts) := by
  unfold list_next_var_rename_move at he
  generalize hq : list_next_var_rename _ ssa (na+2) = q at he
  obtain ⟨ys,st,nt⟩ := q
  have hss : st = ss := congrArg (fun q => q.2.1) he
  subst ss
  have hd := (Aux.ALL_DISTINCT_iff _).mpr (Aux.M12PartA.keys_nodup (sptree.union cuts.1 cuts.2))
  have hl := list_next_var_rename_lemma_2 _ ssa (na+2) hd
  rw [hq] at hl
  dsimp only at hl
  have hb := list_next_var_rename_lemma_1 _ ssa (na+2) ys st nt hq
  have hk : ∀ v, sptree.domain (sptree.union cuts.1 cuts.2) v → is_stack_var (option_lookup st v) := by
    intro v hv
    have hm : v ∈ (sptree.toAList (sptree.union cuts.1 cuts.2)).map Prod.fst := by
      change HOL.LIST_TO_SET _ v
      rw [Aux.M12PartA.keys_domain]
      exact hv
    have hm' : option_lookup st v ∈ ys := by
      rw [hl.1]
      exact List.mem_map.mpr ⟨v,hm,rfl⟩
    rw [hb.2.1] at hm'
    obtain ⟨i,_,hi⟩ := List.mem_map.mp hm'
    rw [← hi]
    unfold is_stack_var is_alloc_var at *
    omega
  simp only [every_name,Aux.M12PartA.keys_every,apply_nummaps_key,apply_nummap_key_domain]
  constructor <;> intro n hn <;> obtain ⟨v,rfl,hv⟩ := hn
  · exact hk v (by rw [Aux.M12PartA.domain_union]; exact Or.inl hv)
  · exact hk v (by rw [Aux.M12PartA.domain_union]; exact Or.inr hv)

/- HOL4: ∀bits prog ssa na lt. is_alloc_var na /\ ssa_map_ok na ssa ⇒ pre_alloc_conventions (FST (ssa_cc_trans bits prog ssa na lt)) -/
theorem ssa_cc_trans_pre_alloc_conventions (bits : Nat) (prog : wordLang.prog) (ssa : HOL.num_map Nat) (na : Nat) (lt : List (HOL.num_map Nat × HOL.num_map Unit × HOL.num_map Unit)) : is_alloc_var na ∧ ssa_map_ok na ssa → pre_alloc_conventions (ssa_cc_trans bits prog ssa na lt).1 := by
  fun_induction ssa_cc_trans bits prog ssa na lt
  all_goals try dsimp only at *
  all_goals simp_all [ssa_cc_trans,pre_alloc_conventions,every_stack_var,call_arg_convention,
    Aux.M12PartA.index_double,Aux.M12PartA.index_double_succ,Aux.M12PartA.index_double_add,Aux.length_GENLIST]
  all_goals
    intros ha hm
    grind only [→ ssa_cc_trans_props,→ list_next_var_rename_props,→ list_next_var_rename_move_props_2,
      → next_var_rename_props,→ ssa_map_ok_more,ssa_map_ok_inter,→ Aux.M12PartA.loop_bounds,
      → loop_setup_pre_alloc_conventions,→ Aux.M12PartA.rename_move_pre,→ Aux.M12PartA.renamed_stack_cutsets,
      Aux.M12PartA.inst_pre_conventions,Aux.M12PartA.reconcile_pre,fix_inconsistencies_conventions,
      pre_alloc_conventions,every_stack_var,call_arg_convention,Aux.M12PartA.index_double,
      Aux.M12PartA.index_double_succ,Aux.M12PartA.index_double_add,Aux.length_GENLIST]
/- HOL4: is_alloc_var lim ⇒ let (mov,ssa,na) = setup_ssa bits n lim prog in ssa_map_ok na ssa /\ is_alloc_var na /\ pre_alloc_conventions mov /\ lim ≤ na -/
theorem setup_ssa_props_2 (bits n lim : Nat) (prog : wordLang.prog) : is_alloc_var lim → let q := setup_ssa bits n lim prog; ssa_map_ok q.2.2 q.2.1 ∧ is_alloc_var q.2.2 ∧ pre_alloc_conventions q.1 ∧ lim ≤ q.2.2 := by
  intro ha
  unfold setup_ssa
  dsimp only
  generalize hq : list_next_var_rename (even_list n) HOL.LN lim = q
  obtain ⟨ls,ss,nn⟩ := q
  have hm : ssa_map_ok lim (HOL.LN : HOL.num_map Nat) := by
    intro x y hy
    simp [sptree.lookup] at hy
  have hi := list_next_var_rename_props (even_list n) HOL.LN lim ls ss nn hq ⟨Or.inl ha,hm⟩
  exact ⟨hi.2.2.2,hi.2.1 ha,by trivial,hi.1⟩
/- HOL4: ∀n prog. pre_alloc_conventions (full_ssa_cc_trans bits n prog) -/
theorem full_ssa_cc_trans_pre_alloc_conventions : ∀ n prog, pre_alloc_conventions (full_ssa_cc_trans bits n prog) := by
  intro n prog
  have hl := limit_var_props bits prog (limit_var bits prog) rfl
  have hp := setup_ssa_props_2 bits n (limit_var bits prog) prog hl.1
  unfold full_ssa_cc_trans
  dsimp only
  generalize hs : setup_ssa bits n (limit_var bits prog) prog = q at *
  obtain ⟨mov,ssa,na⟩ := q
  dsimp only at hp ⊢
  have ht := ssa_cc_trans_pre_alloc_conventions bits prog ssa na [] ⟨hp.2.1,hp.1⟩
  generalize htrans : ssa_cc_trans bits prog ssa na [] = q at *
  obtain ⟨p,ssa',na'⟩ := q
  dsimp only at ht ⊢
  simpa only [pre_alloc_conventions,every_stack_var,call_arg_convention] using
    And.intro (And.intro hp.2.2.1.1 ht.1) (And.intro hp.2.2.1.2 ht.2)
/- HOL4: ∀ls ssal ssar na l r a b c conf. fake_moves prio ls ssal ssar na = (l,r,a,b,c) ⇒ every_inst distinct_tar_reg l /\ every_inst distinct_tar_reg r -/
theorem fake_moves_distinct_tar_reg (ls : List Nat) (ssal ssar : HOL.num_map Nat) (na : Nat) (l r : wordLang.prog) (a : Nat) (b c : HOL.num_map Nat) (conf : asm.asm_config) (prio : Option (Sum Unit Unit)) : fake_moves prio ls ssal ssar na = (l,r,a,b,c) → every_inst distinct_tar_reg l ∧ every_inst distinct_tar_reg r := by
  induction ls generalizing l r a b c with
  | nil => intro he; cases he; trivial
  | cons x xs ih =>
      intro he
      generalize hq : fake_moves prio xs ssal ssar na = q at he
      obtain ⟨ll,rr,n,sl,sr⟩ := q
      have hi := ih ll rr n sl sr hq
      simp only [fake_moves,hq] at he
      cases hl : sptree.lookup x sl <;> cases hr : sptree.lookup x sr <;>
        simp only [hl,hr] at he <;> cases he <;>
        simpa [every_inst,fake_move,distinct_tar_reg] using hi
/- HOL4: ∀bits prog ssa na lt. is_alloc_var na /\ every_var bits (λx. x < na) prog /\ ssa_map_ok na ssa ⇒ every_inst distinct_tar_reg (FST (ssa_cc_trans bits prog ssa na lt)) -/
theorem _root_.Aux.M12PartA.option_bound (ssa : HOL.num_map Nat) (na x : Nat)
    (ha : is_alloc_var na) (hm : ssa_map_ok na ssa) : option_lookup ssa x < na := by
  cases he : sptree.lookup x ssa with
  | none => simp only [option_lookup,he,Option.getD_none]; unfold is_alloc_var at ha; omega
  | some y => simpa only [option_lookup,he,Option.getD_some] using (hm x y he).2

theorem _root_.Aux.M12PartA.option_ne (ssa : HOL.num_map Nat) (na x : Nat)
    (ha : is_alloc_var na) (hm : ssa_map_ok na ssa) : na ≠ option_lookup ssa x :=
  Nat.ne_of_gt (Aux.M12PartA.option_bound ssa na x ha hm)

theorem _root_.Aux.M12PartA.next_dest (ssa ss : HOL.num_map Nat) (na n nn x : Nat)
    (he : next_var_rename x ssa na = (n,ss,nn)) : n = na := by
  exact (congrArg Prod.fst he).symm

theorem _root_.Aux.M12PartA.inst_distinct (bits : Nat) (i : asm.inst)
    (ssa : HOL.num_map Nat) (na : Nat) (ha : is_alloc_var na) (hm : ssa_map_ok na ssa) :
    every_inst distinct_tar_reg (ssa_cc_trans_inst bits i ssa na).1 := by
  have hb := fun x => Aux.M12PartA.option_bound ssa na x ha hm
  cases i
  case' Arith ar =>
    cases ar
    case' Binop op r1 r2 ri => cases ri
    case' Shift sh r1 r2 ri => cases ri
  case' Mem m r a => cases m <;> cases a
  case' FP fp => cases fp
  all_goals simp [ssa_cc_trans_inst,next_var_rename,every_inst,distinct_tar_reg]
  all_goals try (split <;> simp_all [every_inst,distinct_tar_reg])
  all_goals try (split <;> simp_all [every_inst,distinct_tar_reg])
  all_goals have hzero : na ≠ 0 := by unfold is_alloc_var at ha; omega
  all_goals have height : na ≠ 8 := by unfold is_alloc_var at ha; omega
  all_goals have hne : ∀ x, na ≠ option_lookup ssa x := fun x => Nat.ne_of_gt (hb x)
  all_goals simp_all [ne_comm]

theorem _root_.Aux.M12PartA.rename_move_distinct (ls : List Nat) (ssa : HOL.num_map Nat)
    (na : Nat) (p : wordLang.prog) (ss : HOL.num_map Nat) (nn : Nat)
    (he : list_next_var_rename_move ssa na ls = (p,ss,nn)) :
    every_inst distinct_tar_reg p := by
  unfold list_next_var_rename_move at he
  generalize hq : list_next_var_rename ls ssa na = q at he
  obtain ⟨ys,st,nt⟩ := q
  cases he
  trivial

theorem _root_.Aux.M12PartA.reconcile_distinct (ssa tgt : HOL.num_map Nat) (ns : HOL.num_map Unit) :
    every_inst distinct_tar_reg (ssa_reconcile ssa tgt ns) := by
  unfold ssa_reconcile
  dsimp only
  split <;> trivial

theorem _root_.Aux.M12PartA.fake_distinct (ls : List Nat) (ssa tgt : HOL.num_map Nat)
    (na : Nat) (prio : Option (Sum Unit Unit)) :
    every_inst distinct_tar_reg (fake_moves prio ls ssa tgt na).1 ∧
    every_inst distinct_tar_reg (fake_moves prio ls ssa tgt na).2.1 := by
  induction ls with
  | nil => trivial
  | cons x xs ih =>
      simp only [fake_moves]
      generalize hq : fake_moves prio xs ssa tgt na = q at *
      obtain ⟨l,r,n,sl,sr⟩ := q
      cases hl : sptree.lookup x sl <;> cases hr : sptree.lookup x sr <;>
        simpa [every_inst,fake_move,distinct_tar_reg] using ih

theorem _root_.Aux.M12PartA.fix_distinct (ssa tgt : HOL.num_map Nat)
    (na : Nat) (prio : Option (Sum Unit Unit)) :
    every_inst distinct_tar_reg (fix_inconsistencies prio ssa tgt na).1 ∧
    every_inst distinct_tar_reg (fix_inconsistencies prio ssa tgt na).2.1 := by
  unfold fix_inconsistencies
  dsimp only
  generalize hm : merge_moves _ ssa tgt na = m
  obtain ⟨lm,rm,n,sl,sr⟩ := m
  simpa only [every_inst,true_and] using Aux.M12PartA.fake_distinct
    ((sptree.toAList (sptree.union ssa tgt)).map Prod.fst) sl sr n prio

theorem _root_.Aux.M12PartA.trans_distinct (bits : Nat) (prog : wordLang.prog)
    (ssa : HOL.num_map Nat) (na : Nat) (lt : List (HOL.num_map Nat × HOL.num_map Unit × HOL.num_map Unit)) :
    is_alloc_var na → ssa_map_ok na ssa → every_inst distinct_tar_reg (ssa_cc_trans bits prog ssa na lt).1 := by
  fun_induction ssa_cc_trans bits prog ssa na lt
  all_goals try dsimp only at *
  all_goals try simp_all [ssa_cc_trans,every_inst,distinct_tar_reg]
  all_goals
    intros ha hm
    grind only [→ ssa_cc_trans_props,→ list_next_var_rename_props,→ list_next_var_rename_move_props_2,
      → next_var_rename_props,→ ssa_map_ok_more,ssa_map_ok_inter,→ Aux.M12PartA.loop_bounds,
      → loop_setup_every_inst_distinct_tar_reg,→ Aux.M12PartA.rename_move_distinct,
      Aux.M12PartA.inst_distinct,Aux.M12PartA.reconcile_distinct,Aux.M12PartA.fix_distinct,
      every_inst,distinct_tar_reg,Aux.M12PartA.option_ne,→ Aux.M12PartA.next_dest]

theorem ssa_cc_trans_distinct_tar_reg (bits : Nat) (prog : wordLang.prog) (ssa : HOL.num_map Nat) (na : Nat) (lt : List (HOL.num_map Nat × HOL.num_map Unit × HOL.num_map Unit)) : is_alloc_var na ∧ every_var bits (fun x => x < na) prog ∧ ssa_map_ok na ssa → every_inst distinct_tar_reg (ssa_cc_trans bits prog ssa na lt).1 := by
  rintro ⟨ha,_,hm⟩
  exact Aux.M12PartA.trans_distinct bits prog ssa na lt ha hm
/- HOL4: ∀n prog. every_inst distinct_tar_reg (full_ssa_cc_trans bits n prog) -/
theorem full_ssa_cc_trans_distinct_tar_reg : ∀ n prog, every_inst distinct_tar_reg (full_ssa_cc_trans bits n prog) := by
  intro n prog
  have hl := limit_var_props bits prog (limit_var bits prog) rfl
  have hp := setup_ssa_props_2 bits n (limit_var bits prog) prog hl.1
  have hm : every_inst distinct_tar_reg (setup_ssa bits n (limit_var bits prog) prog).1 := by
    unfold setup_ssa
    generalize list_next_var_rename (even_list n) HOL.LN (limit_var bits prog) = q
    obtain ⟨newls,ssa,na⟩ := q
    simp [every_inst]
  unfold full_ssa_cc_trans
  dsimp only
  generalize hs : setup_ssa bits n (limit_var bits prog) prog = q at *
  obtain ⟨mov,ssa,na⟩ := q
  dsimp only at hp hm ⊢
  have hv := Aux.M12PartA.every_vars_mono bits prog (fun x => x < limit_var bits prog)
    (fun x => x < na) hl.2 (fun x hx => Nat.lt_of_lt_of_le hx hp.2.2.2)
  have ht := ssa_cc_trans_distinct_tar_reg bits prog ssa na [] ⟨hp.2.1,hv,hp.1⟩
  generalize htrans : ssa_cc_trans bits prog ssa na [] = q at *
  obtain ⟨p,ssa',na'⟩ := q
  simpa only [every_inst] using And.intro hm ht
/- HOL4: exp_to_addr exp = SOME (Addr n c) <=> (exp = Var n /\ c = 0) \/ (?offset. exp = Op Add [Var n; Const offset] /\ c = offset) -/
theorem exp_to_addr_ShareInst (exp : wordLang.exp) (n : Nat) (c : Int) : exp_to_addr exp = some (.Addr n c) ↔ (exp = .Var n ∧ c = 0) ∨ (∃ offset, exp = .Op .Add [.Var n, .Const offset] ∧ c = offset) := by
  constructor
  · intro h
    unfold exp_to_addr at h
    split at h
    · cases h; exact Or.inl ⟨rfl,rfl⟩
    · cases h; exact Or.inr ⟨_,rfl,rfl⟩
    · cases h
  · rintro (⟨rfl,rfl⟩ | ⟨offset,rfl,rfl⟩) <;> simp [exp_to_addr]
/- HOL4: fake_moves ... = (...) ⇒ full_inst_ok_less conf l /\ full_inst_ok_less conf r /\ every_inst distinct_tar_reg l /\ every_inst distinct_tar_reg r -/
theorem fake_moves_conventions2 (ls : List Nat) (ssal ssar : HOL.num_map Nat) (na : Nat) (l r : wordLang.prog) (a : Nat) (b c : HOL.num_map Nat) (conf : asm.asm_config) (prio : Option (Sum Unit Unit)) : fake_moves prio ls ssal ssar na = (l,r,a,b,c) → full_inst_ok_less conf l ∧ full_inst_ok_less conf r ∧ every_inst distinct_tar_reg l ∧ every_inst distinct_tar_reg r := by
  intro he
  have hd := fake_moves_distinct_tar_reg ls ssal ssar na l r a b c conf prio he
  suffices hf : full_inst_ok_less conf l ∧ full_inst_ok_less conf r from ⟨hf.1,hf.2,hd⟩
  clear hd
  induction ls generalizing l r a b c with
  | nil => cases he; trivial
  | cons x xs ih =>
      generalize hq : fake_moves prio xs ssal ssar na = q at he
      obtain ⟨ll,rr,n,sl,sr⟩ := q
      have hi := ih ll rr n sl sr hq
      simp only [fake_moves,hq] at he
      cases hl : sptree.lookup x sl <;> cases hr : sptree.lookup x sr <;>
        simp only [hl,hr] at he <;> cases he <;>
        simpa [full_inst_ok_less,fake_move,inst_ok_less] using hi
theorem _root_.Aux.M12PartA.option_ne_six (ssa : HOL.num_map Nat) (na x : Nat)
    (hm : ssa_map_ok na ssa) : option_lookup ssa x ≠ 6 := by
  cases he : sptree.lookup x ssa with
  | none => simp [option_lookup,he]
  | some y =>
      have h := (hm x y he).1
      simp only [option_lookup,he,Option.getD_some]
      unfold is_phy_var at h
      omega

theorem _root_.Aux.M12PartA.inst_less (bits : Nat) (i : asm.inst)
    (ssa : HOL.num_map Nat) (na : Nat) (c : asm.asm_config)
    (hbits : asm.isa_bits c = bits) (ha : is_alloc_var na) (hm : ssa_map_ok na ssa)
    (hi : inst_ok_less c i) : full_inst_ok_less c (ssa_cc_trans_inst bits i ssa na).1 := by
  have hb : ∀ x, na ≠ option_lookup ssa x := fun x => Aux.M12PartA.option_ne ssa na x ha hm
  have hz : na ≠ 0 := by unfold is_alloc_var at ha; omega
  have h6 := fun x => Aux.M12PartA.option_ne_six ssa na x hm
  cases i
  case' Arith ar =>
    cases ar
    case' Binop op r1 r2 ri => cases ri
    case' Shift sh r1 r2 ri => cases ri
  case' Mem m r a => cases m <;> cases a
  case' FP fp => cases fp
  all_goals simp_all [ssa_cc_trans_inst,next_var_rename,full_inst_ok_less,inst_ok_less]
  all_goals try split
  all_goals try simp_all [full_inst_ok_less,inst_ok_less]
  all_goals try split
  all_goals try simp_all [full_inst_ok_less,inst_ok_less]
  all_goals intro _ he
  all_goals exact hb _ he.symm

theorem _root_.Aux.M12PartA.rename_move_less (ls : List Nat) (ssa : HOL.num_map Nat)
    (na : Nat) (p : wordLang.prog) (ss : HOL.num_map Nat) (nn : Nat) (c : asm.asm_config)
    (he : list_next_var_rename_move ssa na ls = (p,ss,nn)) : full_inst_ok_less c p := by
  unfold list_next_var_rename_move at he
  generalize hq : list_next_var_rename ls ssa na = q at he
  obtain ⟨ys,st,nt⟩ := q
  cases he
  trivial

theorem _root_.Aux.M12PartA.reconcile_less (ssa tgt : HOL.num_map Nat) (ns : HOL.num_map Unit)
    (c : asm.asm_config) : full_inst_ok_less c (ssa_reconcile ssa tgt ns) := by
  unfold ssa_reconcile
  dsimp only
  split <;> trivial

theorem _root_.Aux.M12PartA.fake_less (ls : List Nat) (ssa tgt : HOL.num_map Nat)
    (na : Nat) (prio : Option (Sum Unit Unit)) (c : asm.asm_config) :
    full_inst_ok_less c (fake_moves prio ls ssa tgt na).1 ∧
    full_inst_ok_less c (fake_moves prio ls ssa tgt na).2.1 := by
  induction ls with
  | nil => trivial
  | cons x xs ih =>
      simp only [fake_moves]
      generalize hq : fake_moves prio xs ssa tgt na = q at *
      obtain ⟨l,r,n,sl,sr⟩ := q
      cases hl : sptree.lookup x sl <;> cases hr : sptree.lookup x sr <;>
        simpa [full_inst_ok_less,fake_move,inst_ok_less] using ih

theorem _root_.Aux.M12PartA.fix_less (ssa tgt : HOL.num_map Nat)
    (na : Nat) (prio : Option (Sum Unit Unit)) (c : asm.asm_config) :
    full_inst_ok_less c (fix_inconsistencies prio ssa tgt na).1 ∧
    full_inst_ok_less c (fix_inconsistencies prio ssa tgt na).2.1 := by
  unfold fix_inconsistencies
  dsimp only
  generalize hm : merge_moves _ ssa tgt na = m
  obtain ⟨lm,rm,n,sl,sr⟩ := m
  simpa only [full_inst_ok_less,true_and] using Aux.M12PartA.fake_less
    ((sptree.toAList (sptree.union ssa tgt)).map Prod.fst) sl sr n prio c

theorem _root_.Aux.M12PartA.share_less (op : asm.memop) (v : Nat) (exp : wordLang.exp)
    (ssa : HOL.num_map Nat) (c : asm.asm_config) (hv : Nat)
    (hi : full_inst_ok_less c (.ShareInst op v exp)) :
    full_inst_ok_less c (.ShareInst op hv (ssa_cc_trans_exp ssa exp)) := by
  cases he : exp_to_addr exp with
  | none => simp [full_inst_ok_less,he] at hi
  | some a =>
      obtain ⟨n,w⟩ := a
      rcases (exp_to_addr_ShareInst exp n w).mp he with ⟨rfl,rfl⟩ | ⟨off,rfl,rfl⟩ <;>
        simpa [full_inst_ok_less,ssa_cc_trans_exp,exp_to_addr] using hi

theorem _root_.Aux.M12PartA.trans_less (bits : Nat) (prog : wordLang.prog)
    (ssa : HOL.num_map Nat) (na : Nat) (lt : List (HOL.num_map Nat × HOL.num_map Unit × HOL.num_map Unit))
    (c : asm.asm_config) (hbits : asm.isa_bits c = bits) :
    is_alloc_var na → ssa_map_ok na ssa → full_inst_ok_less c prog →
    full_inst_ok_less c (ssa_cc_trans bits prog ssa na lt).1 := by
  fun_induction ssa_cc_trans bits prog ssa na lt
  case case24 =>
    intros
    first | assumption | exact Aux.M12PartA.share_less _ _ _ _ _ _ ‹_›
  case case25 =>
    intros
    first | assumption | exact Aux.M12PartA.share_less _ _ _ _ _ _ ‹_›
  all_goals try dsimp only at *
  all_goals try simp_all [ssa_cc_trans,full_inst_ok_less]
  all_goals
    intros
    grind only [→ ssa_cc_trans_props,→ list_next_var_rename_props,→ list_next_var_rename_move_props_2,
      → next_var_rename_props,→ ssa_map_ok_more,ssa_map_ok_inter,→ Aux.M12PartA.loop_bounds,
      loop_setup_full_inst_ok_less,Aux.M12PartA.rename_move_less,
      Aux.M12PartA.inst_less,Aux.M12PartA.reconcile_less,Aux.M12PartA.fix_less,
      full_inst_ok_less,Aux.M12PartA.share_less]

/- HOL4: ∀bits prog ssa na lt c. isa_bits c = bits /\ every_var bits (λx. x < na) prog /\ is_alloc_var na /\ ssa_map_ok na ssa /\ full_inst_ok_less c prog ⇒ full_inst_ok_less c (FST (ssa_cc_trans bits prog ssa na lt)) -/
theorem ssa_cc_trans_full_inst_ok_less (bits : Nat) (prog : wordLang.prog) (ssa : HOL.num_map Nat) (na : Nat) (lt : List (HOL.num_map Nat × HOL.num_map Unit × HOL.num_map Unit)) (c : asm.asm_config) : asm.isa_bits c = bits ∧ every_var bits (fun x => x < na) prog ∧ is_alloc_var na ∧ ssa_map_ok na ssa ∧ full_inst_ok_less c prog → full_inst_ok_less c (ssa_cc_trans bits prog ssa na lt).1 := by
  rintro ⟨hb,_,ha,hm,hi⟩
  exact Aux.M12PartA.trans_less bits prog ssa na lt c hb ha hm hi
/- HOL4: ∀prog n c. isa_bits c = bits ∧ full_inst_ok_less c prog ⇒ full_inst_ok_less c (full_ssa_cc_trans bits n prog) -/
theorem full_ssa_cc_trans_full_inst_ok_less : ∀ (prog : wordLang.prog) (n : Nat) (c : asm.asm_config), asm.isa_bits c = bits ∧ full_inst_ok_less c prog → full_inst_ok_less c (full_ssa_cc_trans bits n prog) := by
  rintro prog n c ⟨hc,hcprog⟩
  have hl := limit_var_props bits prog (limit_var bits prog) rfl
  have hp := setup_ssa_props_2 bits n (limit_var bits prog) prog hl.1
  have hm : full_inst_ok_less c (setup_ssa bits n (limit_var bits prog) prog).1 := by
    unfold setup_ssa
    generalize list_next_var_rename (even_list n) HOL.LN (limit_var bits prog) = q
    obtain ⟨newls,ssa,na⟩ := q
    simp [full_inst_ok_less]
  unfold full_ssa_cc_trans
  dsimp only
  generalize hs : setup_ssa bits n (limit_var bits prog) prog = q at *
  obtain ⟨mov,ssa,na⟩ := q
  dsimp only at hp hm ⊢
  have hv := Aux.M12PartA.every_vars_mono bits prog (fun x => x < limit_var bits prog)
    (fun x => x < na) hl.2 (fun x hx => Nat.lt_of_lt_of_le hx hp.2.2.2)
  have ht := ssa_cc_trans_full_inst_ok_less bits prog ssa na [] c ⟨hc,hv,hp.2.1,hp.1,hcprog⟩
  generalize htrans : ssa_cc_trans bits prog ssa na [] = q at *
  obtain ⟨p,ssa',na'⟩ := q
  simpa only [full_inst_ok_less] using And.intro hm ht
/- HOL4: ∀prog f. every_var bits (λx. is_phy_var x ⇒ f x = x) prog /\ call_arg_convention prog ⇒ call_arg_convention (apply_colour f prog) -/
theorem _root_.Aux.M12PartA.colour_inst_conventions (bits : Nat) (f : Nat → Nat) (i : asm.inst)
    (hv : every_var_inst bits (fun x => is_phy_var x → f x = x) i)
    (hc : inst_arg_convention i) : inst_arg_convention (apply_colour_inst f i) := by
  cases i
  case' Arith ar =>
    cases ar
    case' Shift sh r1 r2 ri => cases ri
  case' Mem op r ad => cases op <;> cases ad
  case' FP fp => cases fp
  all_goals simp_all [every_var_inst,every_var_imm,inst_arg_convention,apply_colour_inst,apply_colour_imm,is_phy_var]

theorem _root_.Aux.M12PartA.colour_call_conventions (bits : Nat) (f : Nat → Nat)
    (fuel : Nat) (prog : wordLang.prog) (hs : sizeOf prog ≤ fuel)
    (hp : every_var bits (fun x => is_phy_var x → f x = x) prog)
    (hc : call_arg_convention prog) : call_arg_convention (apply_colour_fuel fuel f prog) := by
  have hlist (ls : List Nat) (offset : Nat)
      (hv : HOL.EVERY (fun x => is_phy_var x → f x = x) ls)
      (he : ls = HOL.GENLIST (fun x => 2 * (x + offset)) ls.length) : ls.map f = ls := by
    calc
      ls.map f = ls.map id := by
        apply List.map_congr_left
        intro x hx
        have hphy : is_phy_var x := by
          rw [he] at hx
          simp only [Aux.GENLIST_eq,List.mem_map] at hx
          obtain ⟨j,hj,rfl⟩ := hx
          simp [is_phy_var]
        exact ((Aux.EVERY_iff _ _).mp hv) x hx hphy
      _ = ls := List.map_id ls
  induction fuel generalizing prog with
  | zero => exact hc
  | succ fuel ih =>
      cases prog with
      | Inst i => exact Aux.M12PartA.colour_inst_conventions bits f i hp hc
      | MustTerminate p => exact ih p (by simp at hs; omega) hp hc
      | Seq p q => exact ⟨ih p (by simp at hs; omega) hp.1 hc.1,ih q (by simp at hs; omega) hp.2 hc.2⟩
      | If c n ri p q => exact ⟨ih p (by simp at hs; omega) hp.2.2.1 hc.1,ih q (by simp at hs; omega) hp.2.2.2 hc.2⟩
      | Loop ns p es => exact ih p (by simp at hs; omega) hp.2.1 hc
      | Return n vs =>
          have hvs := hlist vs 1 hp.2 hc
          simpa only [apply_colour_fuel,call_arg_convention,hvs,List.length_map] using hc
      | Call ret dest args handler =>
          cases hret : ret with
          | none =>
              simp only [hret] at hp hc
              unfold every_var at hp
              unfold call_arg_convention at hc
              have hargs := hlist args 0 hp.1 (by simpa using hc)
              simpa only [apply_colour_fuel,hret,Option.map_none,call_arg_convention,hargs,List.length_map] using hc
          | some ret =>
              obtain ⟨vs,ns,p,a,b⟩ := ret
              simp only [hret] at hp hc
              unfold every_var at hp
              unfold call_arg_convention at hc
              have hargs := hlist args 1 hp.1 hc.1
              have hvs := hlist vs 1 hp.2.1 hc.2.1
              have hbody := ih p (by simp [hret] at hs; omega) hp.2.2.2.1 hc.2.2.1
              cases hhandler : handler with
              | none =>
                  simpa only [apply_colour_fuel,hret,hhandler,Option.map_none,Option.map_some,
                    call_arg_convention,hargs,hvs,List.length_map] using
                    And.intro hc.1 (And.intro hc.2.1 (And.intro hbody True.intro))
              | some handler =>
                  obtain ⟨v,q,c,d⟩ := handler
                  simp only [hhandler] at hp hc
                  have hv : f v = v := hp.2.2.2.2.1 (by simp [hc.2.2.2.1,is_phy_var])
                  have hq := ih q (by simp [hret,hhandler] at hs; omega) hp.2.2.2.2.2 hc.2.2.2.2
                  simpa only [apply_colour_fuel,hret,hhandler,Option.map_some,call_arg_convention,
                    hargs,hvs,List.length_map,hv] using
                    And.intro hc.1 (And.intro hc.2.1 (And.intro hbody (And.intro hc.2.2.2.1 hq)))
      | _ => clear hlist; simp_all [apply_colour_fuel,call_arg_convention,every_var,is_phy_var]

theorem call_arg_convention_preservation (bits : Nat) (prog : wordLang.prog) (f : Nat → Nat) : every_var bits (fun x => is_phy_var x → f x = x) prog ∧ call_arg_convention prog → call_arg_convention (apply_colour f prog) := by
  rintro ⟨hp,hc⟩
  exact Aux.M12PartA.colour_call_conventions bits f (sizeOf prog) prog (Nat.le_refl _) hp hc
/- HOL4: ∀bits P inst Q f. every_var_inst bits P inst ∧ (∀x. P x ⇒ Q (f x)) ⇒ every_var_inst bits Q (apply_colour_inst f inst) -/
theorem every_var_inst_apply_colour_inst : ∀ bits P inst Q f, every_var_inst bits P inst ∧ (∀ x, P x → Q (f x)) → every_var_inst bits Q (apply_colour_inst f inst) := by
  intro bits P i Q f
  cases i with
  | Skip => simp [every_var_inst, apply_colour_inst]
  | Const r w => simp only [every_var_inst, apply_colour_inst]; exact fun h => h.2 r h.1
  | Arith a =>
      cases a with
      | Binop op a b ri | Shift op a b ri =>
          cases ri <;> simp only [every_var_inst, every_var_imm, apply_colour_inst, apply_colour_imm] <;>
            intro h <;> obtain ⟨hp, hf⟩ := h <;> rcases hp with ⟨h₁, h₂, h₃⟩ <;>
            exact ⟨hf _ h₁, hf _ h₂, by first | exact hf _ h₃ | trivial⟩
      | Div a b c =>
          simp only [every_var_inst, apply_colour_inst]
          rintro ⟨⟨h₁,h₂,h₃⟩,hf⟩
          exact ⟨hf _ h₁,hf _ h₂,hf _ h₃⟩
      | LongDiv a b c d e =>
          simp only [every_var_inst, apply_colour_inst]
          rintro ⟨⟨h₁,h₂,h₃,h₄,h₅⟩,hf⟩
          exact ⟨hf _ h₁,hf _ h₂,hf _ h₃,hf _ h₄,hf _ h₅⟩
      | LongMul a b c d | AddCarry a b c d | AddOverflow a b c d | SubOverflow a b c d | IMul a b c d | IDiv a b c d =>
          simp only [every_var_inst, apply_colour_inst]
          rintro ⟨⟨h₁,h₂,h₃,h₄⟩,hf⟩
          exact ⟨hf _ h₁,hf _ h₂,hf _ h₃,hf _ h₄⟩
  | Mem m r a => cases a; cases m <;> simp only [every_var_inst, apply_colour_inst] <;> rintro ⟨hp,hf⟩ <;> first | trivial | exact ⟨hf _ hp.1, hf _ hp.2⟩
  | FP fp =>
      cases fp <;> simp only [every_var_inst, apply_colour_inst] <;> (try split) <;>
        rintro ⟨hp,hf⟩ <;> first | trivial | exact hf _ hp | exact ⟨hf _ hp.1, hf _ hp.2⟩
/- HOL4: ∀P exp Q f. every_var_exp P exp ∧ (∀x. P x ⇒ Q (f x)) ⇒ every_var_exp Q (apply_colour_exp f exp) -/
theorem every_var_exp_apply_colour_exp : ∀ P exp Q f, every_var_exp P exp ∧ (∀ x, P x → Q (f x)) → every_var_exp Q (apply_colour_exp f exp) := by
  intro P exp
  induction exp using wordLang.exp.rec
    (motive_2 := fun es => ∀ Q f, (∀ e ∈ es, every_var_exp P e) ∧ (∀ x, P x → Q (f x)) →
      ∀ e ∈ es.map (apply_colour_exp f), every_var_exp Q e) with
  | Const w => intros; simp [apply_colour_exp, every_var_exp]
  | Var n => intro Q f h; simpa [apply_colour_exp, every_var_exp] using h.2 n (by simpa [every_var_exp] using h.1)
  | Lookup n => intros; simp [apply_colour_exp, every_var_exp]
  | Load e ih => simpa only [apply_colour_exp, every_var_exp] using ih
  | Op op es ih => simpa only [apply_colour_exp, every_var_exp] using ih
  | Shift sh e1 e2 ih1 ih2 =>
      intro Q f h
      simp only [apply_colour_exp, every_var_exp] at h ⊢
      exact ⟨ih1 Q f ⟨h.1.1, h.2⟩, ih2 Q f ⟨h.1.2, h.2⟩⟩
  | nil Q f h e he => cases he
  | cons e es ih1 ih2 Q f h x hx =>
      simp only [List.map_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ih1 Q f ⟨h.1 e (by simp), h.2⟩
      · exact ih2 Q f ⟨fun e he => h.1 e (by simp [he]), h.2⟩ x hx
/- HOL4: ∀f names P Q. EVERY P (MAP FST (toAList names)) /\ (∀x. P x ⇒ Q (f x)) ⇒ EVERY Q (MAP FST (toAList (fromAList (MAP (λ(x,y). (f x,())) (toAList names))))) -/
theorem every_apply_nummap_key_helper {α : Type} (f : Nat → Nat) (names : HOL.num_map α) (P Q : Nat → Prop) : HOL.EVERY P (List.map Prod.fst (sptree.toAList names)) ∧ (∀ x, P x → Q (f x)) → HOL.EVERY Q (List.map Prod.fst (sptree.toAList (apply_nummap_key f names))) := by
  simp only [Aux.M12PartA.keys_every, apply_nummap_key_domain]
  rintro ⟨h, hf⟩ n ⟨x, rfl, hx⟩
  exact hf x (h x hx)
/- HOL4: ∀bits P prog Q f. every_var bits P prog ∧ (∀x. P x ⇒ Q (f x)) ⇒ every_var bits Q (apply_colour f prog) -/
theorem _root_.Aux.M12PartA.colour_vars_fuel (bits : Nat) (P Q : Nat → Prop) (f : Nat → Nat)
    (hf : ∀ x, P x → Q (f x)) (fuel : Nat) (prog : wordLang.prog)
    (hs : sizeOf prog ≤ fuel) (hp : every_var bits P prog) :
    every_var bits Q (apply_colour_fuel fuel f prog) := by
  have hlist (ls : List Nat) (h : HOL.EVERY P ls) : HOL.EVERY Q (ls.map f) := by
    simp only [Aux.EVERY_iff] at h ⊢
    rintro n hn
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hn
    exact hf x (h x hx)
  have hnames (ns : wordLang.cutsets) (h : every_name P ns) : every_name Q (apply_nummaps_key f ns) :=
    ⟨every_apply_nummap_key_helper f ns.1 P Q ⟨h.1,hf⟩,
      every_apply_nummap_key_helper f ns.2 P Q ⟨h.2,hf⟩⟩
  have he (e : wordLang.exp) (h : every_var_exp P e) := every_var_exp_apply_colour_exp P e Q f ⟨h,hf⟩
  have hi (i : asm.inst) (h : every_var_inst bits P i) := every_var_inst_apply_colour_inst bits P i Q f ⟨h,hf⟩
  have himm (ri : asm.reg_imm) (h : every_var_imm P ri) : every_var_imm Q (apply_colour_imm f ri) := by
    cases ri <;> simp_all [every_var_imm,apply_colour_imm]
  induction fuel generalizing prog with
  | zero => cases prog <;> simp_all
  | succ fuel ih =>
      cases prog with
      | MustTerminate p =>
          exact ih p (by simp_all; omega) hp
      | Seq p q =>
          exact ⟨ih p (by simp_all; omega) hp.1, ih q (by simp_all; omega) hp.2⟩
      | If c n ri p q =>
          exact ⟨hf n hp.1, himm ri hp.2.1, ih p (by simp_all; omega) hp.2.2.1,
            ih q (by simp_all; omega) hp.2.2.2⟩
      | Loop ns p es =>
          exact ⟨every_apply_nummap_key_helper f ns P Q ⟨hp.1,hf⟩,
            ih p (by simp_all; omega) hp.2.1,
            every_apply_nummap_key_helper f es P Q ⟨hp.2.2,hf⟩⟩
      | Call ret dest args handler =>
          cases ret with
          | none => exact ⟨hlist args hp.1,trivial⟩
          | some ret =>
              obtain ⟨vs,ns,p,a,b⟩ := ret
              cases handler with
              | none =>
                  exact ⟨hlist args hp.1,hlist vs hp.2.1,hnames ns hp.2.2.1,
                    ih p (by simp_all; omega) hp.2.2.2.1,trivial⟩
              | some handler =>
                  obtain ⟨v,q,c,d⟩ := handler
                  exact ⟨hlist args hp.1,hlist vs hp.2.1,hnames ns hp.2.2.1,
                    ih p (by simp_all; omega) hp.2.2.2.1,hf v hp.2.2.2.2.1,
                    ih q (by simp_all; omega) hp.2.2.2.2.2⟩
      | Move pri ls =>
          have h := And.intro (hlist _ hp.1) (hlist _ hp.2)
          simpa [apply_colour_fuel,every_var,HOL.MAP,List.map_map,Function.comp_def] using h
      | _ =>
          simp only [apply_colour_fuel,every_var] at hp ⊢
          all_goals first | trivial | grind only

theorem every_var_apply_colour : ∀ bits P prog Q f, every_var bits P prog ∧ (∀ x, P x → Q (f x)) → every_var bits Q (apply_colour f prog) := by
  rintro bits P prog Q f ⟨hp,hf⟩
  exact Aux.M12PartA.colour_vars_fuel bits P Q f hf (sizeOf prog) prog (Nat.le_refl _) hp
/- HOL4: ∀P prog Q f. every_stack_var P prog ∧ (∀x. P x ⇒ Q (f x)) ⇒ every_stack_var Q (apply_colour f prog) -/
theorem _root_.Aux.M12PartA.colour_stack_fuel (P Q : Nat → Prop) (f : Nat → Nat)
    (hf : ∀ x, P x → Q (f x)) (fuel : Nat) (prog : wordLang.prog)
    (hs : sizeOf prog ≤ fuel) (hp : every_stack_var P prog) :
    every_stack_var Q (apply_colour_fuel fuel f prog) := by
  have hnames (ns : wordLang.cutsets) (h : every_name P ns) : every_name Q (apply_nummaps_key f ns) :=
    ⟨every_apply_nummap_key_helper f ns.1 P Q ⟨h.1,hf⟩,
      every_apply_nummap_key_helper f ns.2 P Q ⟨h.2,hf⟩⟩
  induction fuel generalizing prog with
  | zero => cases prog <;> simp_all
  | succ fuel ih =>
      cases prog with
      | MustTerminate p | Loop _ p _ => exact ih p (by simp_all; omega) hp
      | Seq p q | If _ _ _ p q =>
          exact ⟨ih p (by simp_all; omega) hp.1, ih q (by simp_all; omega) hp.2⟩
      | Call ret dest args handler =>
          cases ret with
          | none => trivial
          | some ret =>
              obtain ⟨vs,ns,p,a,b⟩ := ret
              cases handler with
              | none => exact ⟨hnames ns hp.1,ih p (by simp_all; omega) hp.2.1,trivial⟩
              | some handler =>
                  obtain ⟨v,q,c,d⟩ := handler
                  exact ⟨hnames ns hp.1,ih p (by simp_all; omega) hp.2.1,
                    ih q (by simp_all; omega) hp.2.2⟩
      | _ =>
          simp only [apply_colour_fuel,every_stack_var] at hp ⊢
          all_goals first | trivial | exact hnames _ hp

theorem every_stack_var_apply_colour : ∀ P prog Q f, every_stack_var P prog ∧ (∀ x, P x → Q (f x)) → every_stack_var Q (apply_colour f prog) := by
  rintro P prog Q f ⟨hp,hf⟩
  exact Aux.M12PartA.colour_stack_fuel P Q f hf (sizeOf prog) prog (Nat.le_refl _) hp
/- HOL4: ∀exp. every_var_exp (λx. MEM x (get_reads_exp exp)) exp -/
theorem every_var_exp_get_reads_exp (exp : wordLang.exp) : every_var_exp (fun x => List.Mem x (get_reads_exp exp)) exp := by
  apply Aux.M12PartA.every_exp_mono exp _ _ (every_var_exp_get_live_exp exp)
  intro x hx
  apply (Aux.M12PartA.raw_mem_iff _ _).mpr
  exact (congrFun (get_reads_exp_get_live_exp exp) x).mpr hx
/- HOL4: ∀bits prog lt. every_var bits (in_clash_tree (get_clash_tree bits prog lt)) prog -/
theorem _root_.Aux.M12PartA.inst_in_delta (bits : Nat) (i : asm.inst) :
    every_var_inst bits (reg_allocProof.in_clash_tree (get_delta_inst bits i)) i := by
  cases i
  case' Arith a =>
    cases a
    case' Binop _ _ _ ri => cases ri
    case' Shift _ _ _ ri => cases ri
  case' Mem m r a => cases a; cases m
  case' FP fp => cases fp
  all_goals
    by_cases hb : bits = 64
    all_goals simp [get_delta_inst,every_var_inst,every_var_imm,hb,reg_allocProof.in_clash_tree,HOL.MEM]

theorem _root_.Aux.M12PartA.set_mem {α : Type} (s : HOL.set α) (x : α) :
    x ∈ s ↔ s x := Iff.rfl

theorem _root_.Aux.M12PartA.vars_in_tree_fuel (bits fuel : Nat) (prog : wordLang.prog)
    (lt : List (HOL.num_set × HOL.num_set)) (hs : sizeOf prog ≤ fuel) :
    every_var bits (reg_allocProof.in_clash_tree (get_clash_tree_fuel fuel bits prog lt)) prog := by
  have he (e : wordLang.exp) (P : Nat → Prop) (h : ∀ x, x ∈ get_reads_exp e → P x) : every_var_exp P e :=
    Aux.M12PartA.every_exp_mono e _ _ (every_var_exp_get_reads_exp e) h
  induction fuel generalizing prog lt with
  | zero => cases prog <;> simp_all
  | succ fuel ih =>
      have trans (p : wordLang.prog) (lt' : List (HOL.num_set × HOL.num_set))
          (hs' : sizeOf p ≤ fuel) (P : Nat → Prop)
          (hf : ∀ x, reg_allocProof.in_clash_tree (get_clash_tree_fuel fuel bits p lt') x → P x) :
          every_var bits P p :=
        Aux.M12PartA.every_vars_mono bits p _ P (ih p lt' hs') hf
      cases prog with
      | Inst i => exact Aux.M12PartA.inst_in_delta bits i
      | MustTerminate p => exact ih p lt (by simp_all; omega)
      | Seq p q =>
          exact ⟨trans p lt (by simp_all; omega) _ (fun x hx => Or.inl hx),
            trans q lt (by simp_all; omega) _ (fun x hx => Or.inr hx)⟩
      | If c r ri p q =>
          cases ri <;>
            simp only [every_var,every_var_imm,get_clash_tree_fuel]
          all_goals
            refine ⟨?_,?_,trans p lt (by simp_all; omega) _ ?_,trans q lt (by simp_all; omega) _ ?_⟩
            all_goals simp only [reg_allocProof.in_clash_tree,HOL.MEM,List.mem_cons,List.not_mem_nil]
            all_goals grind only
      | Loop ns p es =>
          refine ⟨?_,trans p ((ns,es)::lt) (by simp_all; omega) _ ?_,?_⟩
          · simp only [Aux.M12PartA.keys_every,get_clash_tree_fuel,reg_allocProof.in_clash_tree,Aux.M12PartA.set_mem]
            grind only
          · intro x hx; exact Or.inr (Or.inr (Or.inl hx))
          · simp only [Aux.M12PartA.keys_every,get_clash_tree_fuel,reg_allocProof.in_clash_tree,Aux.M12PartA.set_mem]
            grind only
      | Call ret dest args handler =>
          cases ret with
          | none => simp [every_var,get_clash_tree_fuel,reg_allocProof.in_clash_tree,Aux.M12PartA.set_mem,
              domain_numset_list_insert,Aux.EVERY_iff,HOL.UNION,HOL.LIST_TO_SET] <;> grind only
          | some ret =>
              obtain ⟨vs,ns,p,a,b⟩ := ret
              cases handler with
              | none =>
                  refine ⟨?_,?_,?_,trans p lt (by simp_all; omega) _ ?_,True.intro⟩
                  all_goals try simp only [every_name,Aux.M12PartA.keys_every]
                  all_goals simp only [get_clash_tree_fuel,
                    reg_allocProof.in_clash_tree,Aux.M12PartA.set_mem,domain_numset_list_insert,
                    Aux.M12PartA.domain_union,HOL.UNION,HOL.LIST_TO_SET,Aux.EVERY_iff]
                  all_goals grind only
              | some handler =>
                  obtain ⟨v,q,c,d⟩ := handler
                  refine ⟨?_,?_,?_,trans p lt (by simp_all; omega) _ ?_,?_,
                    trans q lt (by simp_all; omega) _ ?_⟩
                  all_goals try simp only [every_name,Aux.M12PartA.keys_every]
                  all_goals simp only [get_clash_tree_fuel,
                    reg_allocProof.in_clash_tree,Aux.M12PartA.set_mem,domain_numset_list_insert,
                    Aux.M12PartA.domain_union,Aux.M12PartA.domain_insert,HOL.UNION,HOL.INSERT,HOL.LIST_TO_SET,Aux.EVERY_iff]
                  all_goals grind only
      | ShareInst op v e =>
          simp only [get_clash_tree_fuel]
          split <;> refine ⟨?_,he e _ ?_⟩ <;> simp [reg_allocProof.in_clash_tree,HOL.MEM] <;> grind only
      | Assign n e | Store e n =>
          refine ⟨?_,he e _ ?_⟩ <;> simp [get_clash_tree_fuel,reg_allocProof.in_clash_tree,HOL.MEM] <;> grind only
      | Set n e => exact he e _ (by simp [get_clash_tree_fuel,reg_allocProof.in_clash_tree,HOL.MEM])
      | _ =>
          simp only [every_var,every_name,Aux.M12PartA.keys_every] <;>
            simp [every_var,get_clash_tree_fuel,reg_allocProof.in_clash_tree,HOL.MEM,
            Aux.EVERY_iff,every_name,Aux.M12PartA.keys_every,Aux.M12PartA.domain_union,HOL.UNION,Aux.M12PartA.set_mem]
          all_goals grind only

theorem every_var_in_get_clash_tree (bits : Nat) (prog : wordLang.prog) (lt : List (HOL.num_set × HOL.num_set)) : every_var bits (reg_allocProof.in_clash_tree (get_clash_tree bits prog lt)) prog := by
  exact Aux.M12PartA.vars_in_tree_fuel bits (sizeOf prog) prog lt (Nat.le_refl _)
/- HOL4: ∀prog. every_var bits (λx. T) prog -/
theorem every_var_T (bits : Nat) (prog : wordLang.prog) : every_var bits (fun _ => True) prog := by
  have he (e : wordLang.exp) : every_var_exp (fun _ => True) e :=
    Aux.M12PartA.every_exp_mono e _ _ (max_var_exp_max e) (fun _ _ => trivial)
  have hi (i : asm.inst) : every_var_inst bits (fun _ => True) i := by
    have h := every_var_inst_apply_colour_inst bits _ i (fun _ => True) id ⟨max_var_inst_max i, fun _ _ => trivial⟩
    have heq : apply_colour_inst id i = i := by
      have himm (ri : asm.reg_imm) : apply_colour_imm id ri = ri := by cases ri <;> rfl
      cases i with
      | Arith a => cases a <;> simp [apply_colour_inst,himm]
      | Mem m r a => cases a; cases m <;> rfl
      | FP fp => cases fp <;> rfl
      | _ => rfl
    simpa only [heq] using h
  cases prog with
  | MustTerminate p => exact every_var_T bits p
  | Seq p q => exact ⟨every_var_T bits p,every_var_T bits q⟩
  | If c n ri p q =>
      simp only [every_var]
      exact ⟨trivial,by cases ri <;> trivial,every_var_T bits p,every_var_T bits q⟩
  | Loop ns p es => simpa [every_var,Aux.EVERY_iff] using every_var_T bits p
  | Call ret dest args h =>
      cases ret with
      | none => simp [every_var,Aux.EVERY_iff]
      | some r =>
          obtain ⟨vs,ns,p,a,b⟩ := r
          cases h with
          | none => simpa [every_var,every_name,Aux.EVERY_iff] using every_var_T bits p
          | some h =>
              obtain ⟨v,q,a,b⟩ := h
              simpa [every_var,every_name,Aux.EVERY_iff] using And.intro (every_var_T bits p) (every_var_T bits q)
  | _ => simp [every_var,every_name,Aux.EVERY_iff,every_var_imm,he,hi]
termination_by sizeOf prog
decreasing_by all_goals simp_all <;> omega
/- HOL4: every_var bits is_phy_var (apply_colour (total_colour col) prog) -/
theorem every_var_is_phy_var_total_colour (bits : Nat) (col : HOL.num_map Nat) (prog : wordLang.prog) : every_var bits is_phy_var (apply_colour (total_colour col) prog) := by
  apply every_var_apply_colour bits (fun _ => True) prog is_phy_var (total_colour col)
  refine ⟨every_var_T bits prog, ?_⟩
  intro x _
  unfold is_phy_var
  rw [Aux.M12PartA.colour_double]
  omega
/- HOL4: pre_alloc_conventions prog /\ oracle_colour_ok k col_opt (get_clash_tree bits prog lt) prog ls = SOME x ⇒ post_alloc_conventions bits k x -/
theorem oracle_colour_ok_conventions (bits k : Nat) (col_opt : Option (HOL.num_map Nat)) (prog x : wordLang.prog) (lt : List (HOL.num_set × HOL.num_set)) (ls : List (Nat × Nat)) : pre_alloc_conventions prog ∧ oracle_colour_ok k col_opt (get_clash_tree bits prog lt) prog ls = some x → post_alloc_conventions bits k x := by
  rintro ⟨hp,ho⟩
  cases col_opt with
  | none => simp [oracle_colour_ok] at ho
  | some col =>
      unfold oracle_colour_ok at ho
      cases hc : check_clash_tree (total_colour col) (get_clash_tree bits prog lt) HOL.LN HOL.LN with
      | none => simp [hc] at ho
      | some q =>
          simp only [hc] at ho
          split at ho
          next he =>
            cases ho
            refine ⟨every_var_is_phy_var_total_colour bits col prog,he.2.1,?_⟩
            apply call_arg_convention_preservation bits prog (total_colour col)
            refine ⟨?_,hp.2⟩
            apply Aux.M12PartA.every_vars_mono bits prog _ _ (every_var_T bits prog)
            intro n _ hn
            unfold total_colour
            cases hv : sptree.lookup n col with
            | none => simp [hn]
            | some v =>
                have hv' := ((Aux.EVERY_iff _ _).mp he.1) (n,v) (Aux.M12PartA.lookup_mem_alist col n v hv)
                simp only [if_pos hn] at hv'
                unfold is_phy_var at hn
                change 2 * v = n
                omega
          next => simp at ho
/- HOL4: ∀bits fc alg k c prog col_opt. isa_bits c = bits ∧ pre_alloc_conventions prog ⇒ post_alloc_conventions bits k (word_alloc bits fc c alg k prog col_opt) -/
theorem pre_post_conventions_word_alloc : ∀ (bits fc alg k : Nat) (c : asm.asm_config) (prog : wordLang.prog) (col_opt : Option (HOL.num_map Nat)), asm.isa_bits c = bits ∧ pre_alloc_conventions prog → post_alloc_conventions bits k (word_alloc bits fc c alg k prog col_opt) := by
  rintro bits fc alg k c prog col_opt ⟨hc,hp⟩
  unfold word_alloc
  dsimp only
  cases ho : oracle_colour_ok k col_opt (get_clash_tree bits prog []) prog (get_forced c prog []) with
  | some p => exact oracle_colour_ok_conventions bits k col_opt prog p [] (get_forced c prog []) ⟨hp,ho⟩
  | none =>
      generalize hh : get_heuristics alg fc prog = heur
      obtain ⟨moves,costs⟩ := heur
      obtain ⟨col,live,flive,hcol,_,hcolour,_,_⟩ := select_reg_alloc_correct alg k costs moves
        (get_clash_tree bits prog []) (get_forced c prog []) (get_stack_only bits prog)
        (get_forced_in_get_clash_tree bits prog [] c hc)
      rw [hcol]
      have hv := every_var_in_get_clash_tree bits prog []
      have hfix (n : Nat) (hn : reg_allocProof.in_clash_tree (get_clash_tree bits prog []) n)
          (he : is_phy_var n) : total_colour col n = n := by
        have h := (hcolour n hn).2
        rw [if_pos he] at h
        rw [Aux.M12PartA.colour_double,h]
        unfold is_phy_var at he
        omega
      refine ⟨every_var_is_phy_var_total_colour bits col prog,?_,?_⟩
      · apply every_stack_var_apply_colour
          (fun n => reg_allocProof.in_clash_tree (get_clash_tree bits prog []) n ∧ is_stack_var n)
          prog (fun n => n ≥ 2*k) (total_colour col)
        refine ⟨Aux.M12PartA.stack_vars_combine bits _ _ prog hv hp.1,?_⟩
        rintro n ⟨hn,he⟩
        have hnot : ¬ is_phy_var n := by unfold is_phy_var is_stack_var at *; omega
        have h := (hcolour n hn).2
        rw [if_neg hnot,if_pos he] at h
        rw [Aux.M12PartA.colour_double]
        omega
      · apply call_arg_convention_preservation bits prog (total_colour col)
        exact ⟨Aux.M12PartA.every_vars_mono bits prog _ _ hv hfix,hp.2⟩
/- HOL4: ∀f prog c. full_inst_ok_less c prog /\ EVERY (λ(x,y). f x ≠ f y) (get_forced c prog []) ⇒ full_inst_ok_less c (apply_colour f prog) -/
theorem word_alloc_full_inst_ok_less_lem (f : Nat → Nat) (prog : wordLang.prog) (c : asm.asm_config) : full_inst_ok_less c prog ∧ HOL.EVERY (fun p => f p.1 ≠ f p.2) (get_forced c prog []) → full_inst_ok_less c (apply_colour f prog) := by
  rintro ⟨hp,hf⟩
  exact Aux.M12PartA.prog_colour_ok (sizeOf prog) f c prog hp hf
/- HOL4: EVERY (λ(x,y). sp_default spcol x = sp_default spcol y ⇒ x = y) ls /\ EVERY (λx,y. x ≠ y) ls ⇒ EVERY (λ(x,y). total_colour spcol x <> total_colour spcol y) ls -/
theorem forced_distinct_col (spcol : HOL.num_map Nat) (ls : List (Nat × Nat)) : HOL.EVERY (fun p => sp_default spcol p.1 = sp_default spcol p.2 → p.1 = p.2) ls ∧ HOL.EVERY (fun p => p.1 ≠ p.2) ls → HOL.EVERY (fun p => total_colour spcol p.1 ≠ total_colour spcol p.2) ls := by
  rintro ⟨hi,hd⟩
  apply (Aux.EVERY_iff _ _).mpr
  intro p hp he
  have h1 := (Aux.EVERY_iff _ _).mp hi p hp
  have h2 := (Aux.EVERY_iff _ _).mp hd p hp
  rw [Aux.M12PartA.colour_double,Aux.M12PartA.colour_double] at he
  exact h2 (h1 (by omega))
/- HOL4: ∀fc alg k bits prog col_opt c. isa_bits c = bits ∧ full_inst_ok_less c prog ⇒ full_inst_ok_less c (word_alloc bits fc c alg k prog col_opt) -/
theorem word_alloc_full_inst_ok_less : ∀ (fc alg k bits : Nat) (prog : wordLang.prog) (col_opt : Option (HOL.num_map Nat)) (c : asm.asm_config), asm.isa_bits c = bits ∧ full_inst_ok_less c prog → full_inst_ok_less c (word_alloc bits fc c alg k prog col_opt) := by
  rintro fc alg k bits prog col_opt c ⟨hc,hp⟩
  have horacle (p : wordLang.prog)
      (ho : oracle_colour_ok k col_opt (get_clash_tree bits prog []) prog (get_forced c prog []) = some p) :
      full_inst_ok_less c p := by
    cases col_opt with
    | none => simp [oracle_colour_ok] at ho
    | some col =>
        unfold oracle_colour_ok at ho
        cases hcheck : check_clash_tree (total_colour col) (get_clash_tree bits prog []) HOL.LN HOL.LN with
        | none => simp [hcheck] at ho
        | some q =>
            simp only [hcheck] at ho
            split at ho
            next he =>
              cases ho
              exact word_alloc_full_inst_ok_less_lem (total_colour col) prog c ⟨hp,he.2.2⟩
            next => simp at ho
  unfold word_alloc
  dsimp only
  cases ho : oracle_colour_ok k col_opt (get_clash_tree bits prog []) prog (get_forced c prog []) with
  | some p => exact horacle p ho
  | none =>
      generalize hh : get_heuristics alg fc prog = heur
      obtain ⟨moves,costs⟩ := heur
      obtain ⟨col,live,flive,hcol,_,_,_,hf⟩ := select_reg_alloc_correct alg k costs moves
        (get_clash_tree bits prog []) (get_forced c prog []) (get_stack_only bits prog)
        (get_forced_in_get_clash_tree bits prog [] c hc)
      rw [hcol]
      apply word_alloc_full_inst_ok_less_lem
      exact ⟨hp,forced_distinct_col col _ ⟨hf,get_forced_pairwise_distinct c prog [] trivial⟩⟩

end word_allocProof
