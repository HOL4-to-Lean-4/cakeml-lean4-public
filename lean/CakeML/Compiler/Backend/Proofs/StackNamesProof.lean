import CakeML.Compiler.Backend.Semantics.StackProps
import CakeML.Compiler.Backend.StackNames
import CakeML.Prelude.M16Library
import CakeML.Aux.M20PartP.Code
import CakeML.Aux.M20PartP.Inst
import CakeML.Aux.M20PartP.Whole
import CakeML.Aux.M20PartR.Names

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace stack_namesProof
open HOL
open backend_common (metadata)
open misc (tlookup)
open sptree (fromAList toAList)
open stackLang (prog)
open stackSem (state)
open stack_names (compile)
open wordSem (word_loc)

/- HOL4: ∀compile_rest f s.
    rename_state compile_rest f s =
    s with
    <|regs := MAP_KEYS (find_name f) s.regs; code := fromAList (compile f (toAList s.code)); compile := compile_rest;
      compile_oracle := (I ## compile f ## I) ∘ s.compile_oracle; ffi_save_regs := IMAGE (find_name f) s.ffi_save_regs|> -/
def rename_state {α β γ : Type} (compile_rest : β → List (Nat × prog × metadata) → Option (List (word (Fin 8)) × β)) (f : spt Nat) (s : state α β γ) : state α β γ :=
  { s with
    regs := MAP_KEYS (tlookup f) (state.regs s), compile := compile_rest,
    compile_oracle := PAIR_MAP I (PAIR_MAP (compile f) I) ∘ state.compile_oracle s,
    code := fromAList (compile f (toAList (state.code s))), ffi_save_regs := IMAGE (tlookup f) (state.ffi_save_regs s) }

/- HOL4: ∀f code oracle s.
    make_init f code oracle s =
    s with
    <|code := code; regs := MAP_KEYS (LINV (find_name f) 𝕌(:num)) s.regs; compile := (λcfg. s.compile cfg ∘ compile f);
      compile_oracle := oracle; ffi_save_regs := IMAGE (LINV (find_name f) 𝕌(:num)) s.ffi_save_regs|> -/
def make_init {α γ ffi : Type} (f : spt Nat) (code : spt (prog × metadata)) (oracle : Nat → γ × List (Nat × prog × metadata) × List (word α)) (s : state α γ ffi) : state α γ ffi :=
  { s with
    regs := MAP_KEYS (LINV (tlookup f) UNIV) (state.regs s),
    compile := fun cfg => state.compile s cfg ∘ compile f, compile_oracle := oracle, code := code,
    ffi_save_regs := IMAGE (LINV (tlookup f) UNIV) (state.ffi_save_regs s) }

end stack_namesProof

namespace Aux.M20PartP
open HOL

theorem map_keys_update_bij {α β γ : Type} [Nonempty α] [Nonempty γ]
    (bij : α → β) (fm : HOL.fmap α γ) (x : α) (v : γ)
    (h : BIJ bij UNIV UNIV) :
    MAP_KEYS bij (FUPDATE fm (x,v)) = FUPDATE (MAP_KEYS bij fm) (bij x,v) := by
  apply Aux.fmap_ext
  intro y
  simp only [MAP_KEYS]
  change (if IMAGE bij (FDOM (FUPDATE fm (x,v))) y then
      if INJ bij (FDOM (FUPDATE fm (x,v))) UNIV then
        some (FAPPLY (FUPDATE fm (x,v)) (Classical.epsilon (fun z => FDOM (FUPDATE fm (x,v)) z ∧ bij z = y)))
      else some (MAP_KEYS_unspec bij (FUPDATE fm (x,v)) y)
    else none) =
    (if y = bij x then some v
     else if IMAGE bij (FDOM fm) y then
       if INJ bij (FDOM fm) UNIV then
         some (FAPPLY fm (Classical.epsilon (fun z => FDOM fm z ∧ bij z = y)))
       else some (MAP_KEYS_unspec bij fm y)
     else none)
  rcases h with ⟨⟨_, hinj⟩, _, _⟩
  have inj1 : INJ bij (FDOM fm) UNIV :=
    ⟨fun _ _ => trivial, fun a b _ _ hab => hinj a b trivial trivial hab⟩
  have inj2 : INJ bij (FDOM (FUPDATE fm (x,v))) UNIV :=
    ⟨fun _ _ => trivial, fun a b _ _ hab => hinj a b trivial trivial hab⟩
  by_cases hy : y = bij x
  · subst y
    rw [if_pos]
    · rw [if_pos inj2]
      have he : Classical.epsilon (fun z => FDOM (FUPDATE fm (x,v)) z ∧ bij z = bij x) = x := by
        apply hinj
        · exact trivial
        · exact trivial
        · exact (Classical.epsilon_spec (show ∃ z, FDOM (FUPDATE fm (x,v)) z ∧ bij z = bij x from
            ⟨x, And.intro (by simp [FDOM, FUPDATE]) rfl⟩)).2
      rw [he]
      simp [FAPPLY, FUPDATE]
    · exact ⟨x, rfl, by simp [FDOM, FUPDATE]⟩
  · have hxne : ∀ z, bij z = y → z ≠ x := by
      intro z hz hzx
      apply hy
      subst hzx
      exact hz.symm
    have himg : IMAGE bij (FDOM (FUPDATE fm (x,v))) y ↔ IMAGE bij (FDOM fm) y := by
      constructor
      · rintro ⟨z, hz, hmem⟩
        refine ⟨z, hz, ?_⟩
        by_cases ez : z = x
        · exact (hxne z hz.symm ez).elim
        · simpa [FDOM, FUPDATE, ez] using hmem
      · rintro ⟨z, hz, hmem⟩
        refine ⟨z, hz, ?_⟩
        by_cases ez : z = x
        · subst z; simp [FDOM, FUPDATE]
        · simpa [FDOM, FUPDATE, ez] using hmem
    simp only [himg]
    by_cases hi : IMAGE bij (FDOM fm) y
    ·
      have hih : IMAGE bij (FDOM (FUPDATE fm (x,v))) y := himg.mpr hi
      have hpos := hi
      obtain ⟨z0, hz0, hm0⟩ := hi
      have he1 := Classical.epsilon_spec (show ∃ z, FDOM fm z ∧ bij z = y from ⟨z0, hm0, hz0.symm⟩)
      obtain ⟨z1, hz1, hm1⟩ := hih
      have he2 := Classical.epsilon_spec (show ∃ z, FDOM (FUPDATE fm (x,v)) z ∧ bij z = y from ⟨z1, hm1, hz1.symm⟩)
      have ez : Classical.epsilon (fun z => FDOM (FUPDATE fm (x,v)) z ∧ bij z = y) =
          Classical.epsilon (fun z => FDOM fm z ∧ bij z = y) := by
        apply hinj
        · exact trivial
        · exact trivial
        · exact he2.2.trans he1.2.symm
      rw [ez]
      have en : Classical.epsilon (fun z => FDOM fm z ∧ bij z = y) ≠ x := by
        intro ex
        exact hxne _ he1.2 ex
      have h_inj2 := inj2
      rw [if_pos h_inj2]
      simp [hy, hpos, inj1, FAPPLY, FUPDATE, en]
    ·
      have hi' := hi
      have hnot : ¬ IMAGE bij (FDOM (FUPDATE fm (x,v))) y := fun hh => hi' (himg.mp hh)
      simp [hy, hi', hnot]

end Aux.M20PartP

namespace stack_namesProof
open HOL
open asm (asm_config memop reg_imm reg_ok)
open backend_common (metadata)
open ffi (behaviour)
open misc (tlookup)
open sptree (domain fromAList lookup)
open stackLang (Loop prog)
open stackProps (call_args extract_labels fixed_names reg_name stack_asm_name stack_asm_ok)
open stackSem (STOP dec_clock evaluate find_code get_labels get_var get_var_imm loc_check mem_load mem_store result semantics set_fp_var set_var sh_mem_load sh_mem_load16 sh_mem_load32 sh_mem_load_byte sh_mem_op sh_mem_store sh_mem_store16 sh_mem_store32 sh_mem_store_byte state)
open stack_names (comp compile dest_find_name inst_find_name names_ok prog_comp ri_find_name)
open wordSem (buffer word_loc)

/- HOL4: rename_state c f (s with clock := k) = rename_state c f s with clock := k -/
theorem rename_state_with_clock {α β γ : Type} (c : β → List (Nat × prog × metadata) → Option (List (word (Fin 8)) × β)) (f : spt Nat) (k : Nat) (s : state α β γ) :
    rename_state c f { s with clock := k } = { rename_state c f s with clock := k } := by
  simp [rename_state]

/- HOL4: (rename_state c f s).memory = s.memory ∧ ((rename_state c f s).be ⇔ s.be) ∧ (rename_state c f s).mdomain = s.mdomain ∧
  (rename_state c f s).sh_mdomain = s.sh_mdomain ∧ (rename_state c f s).code_buffer = s.code_buffer ∧
  (rename_state c f s).clock = s.clock ∧ (rename_state c f s).compile = c ∧
  ((rename_state c f s).use_stack ⇔ s.use_stack) ∧ (rename_state c f s).fp_regs = s.fp_regs -/
theorem rename_state_const {α β γ : Type} (c : β → List (Nat × prog × metadata) → Option (List (word (Fin 8)) × β)) (f : spt Nat) (s : state α β γ) :
    state.memory (rename_state c f s) = state.memory s ∧
      (state.be (rename_state c f s) = true) = (state.be s = true) ∧
        state.mdomain (rename_state c f s) = state.mdomain s ∧
          state.sh_mdomain (rename_state c f s) = state.sh_mdomain s ∧
            state.code_buffer (rename_state c f s) = state.code_buffer s ∧
              state.clock (rename_state c f s) = state.clock s ∧
                state.compile (rename_state c f s) = c ∧
                  (state.use_stack (rename_state c f s) = true) = (state.use_stack s = true) ∧
                    state.fp_regs (rename_state c f s) = state.fp_regs s := by
  simp [rename_state]

/- HOL4: rename_state c f (s with memory := k) = rename_state c f s with memory := k -/
theorem rename_state_with_memory {α β γ : Type} (c : β → List (Nat × prog × metadata) → Option (List (word (Fin 8)) × β)) (f : spt Nat) (k : word α → word_loc α) (s : state α β γ) :
    rename_state c f { s with memory := k } = { rename_state c f s with memory := k } := by
  simp [rename_state]

/- HOL4: dec_clock (rename_state c x y) = rename_state c x (dec_clock y) -/
theorem dec_clock_rename_state {α β γ : Type} (c : β → List (Nat × prog × metadata) → Option (List (word (Fin 8)) × β)) (x : spt Nat) (y : state α β γ) :
    dec_clock (rename_state c x y) = rename_state c x (dec_clock y) := by
  simp [dec_clock, rename_state]

/- HOL4: mem_load x (rename_state c f s) = mem_load x s -/
theorem mem_load_rename_state {α β γ : Type} (x : word α) (c : β → List (Nat × prog × metadata) → Option (List (word (Fin 8)) × β)) (f : spt Nat) (s : state α β γ) :
    mem_load x (rename_state c f s) = mem_load x s := by
  simp [mem_load, rename_state]

/- HOL4: mem_store x y (rename_state c f s) = OPTION_MAP (rename_state c f) (mem_store x y s) -/
theorem mem_store_rename_state {α β γ : Type} (x : word α) (y : word_loc α) (c : β → List (Nat × prog × metadata) → Option (List (word (Fin 8)) × β)) (f : spt Nat) (s : state α β γ) :
    mem_store x y (rename_state c f s) = OPTION_MAP (rename_state c f) (mem_store x y s) := by
  by_cases h : state.mdomain s x <;> simp [mem_store, rename_state, OPTION_MAP, h]

/- HOL4: find_name f PERMUTES 𝕌(:num) ⇒ get_var (find_name f v) (rename_state c f s) = get_var v s -/
theorem get_var_find_name {α β γ : Type} (f : spt Nat) (v : Nat) (c : β → List (Nat × prog × metadata) → Option (List (word (Fin 8)) × β)) (s : state α β γ) :
    BIJ (tlookup f) UNIV UNIV → get_var (tlookup f v) (rename_state c f s) = get_var v s := by
  intro h
  change FLOOKUP (MAP_KEYS (tlookup f) (state.regs s)) (tlookup f v) = FLOOKUP (state.regs s) v
  rcases h with ⟨⟨_, hinj⟩, _, _⟩
  have hinjdom : INJ (tlookup f) (FDOM (state.regs s)) UNIV :=
    ⟨fun _ _ => trivial, fun x y _ _ hxy => hinj x y trivial trivial hxy⟩
  unfold FLOOKUP MAP_KEYS
  cases hv : (state.regs s).look v with
  | none =>
      have himg : ¬ IMAGE (tlookup f) (FDOM (state.regs s)) (tlookup f v) := by
        intro hi
        rcases hi with ⟨x, hx, he⟩
        have : x = v := hinj x v trivial trivial hx.symm
        subst x
        simp [FDOM, hv] at he
      simp only [himg, ↓reduceIte, hv]
  | some w =>
      have hdom : FDOM (state.regs s) v := by simp [FDOM, hv]
      change (if IMAGE (tlookup f) (FDOM (state.regs s)) (tlookup f v) then
        if INJ (tlookup f) (FDOM (state.regs s)) UNIV then
          some (FAPPLY (state.regs s) (Classical.epsilon (fun x => FDOM (state.regs s) x ∧ tlookup f x = tlookup f v)))
        else some (MAP_KEYS_unspec (tlookup f) (state.regs s) (tlookup f v))
        else none) = some w
      rw [if_pos ⟨v, rfl, hdom⟩, if_pos hinjdom]
      have he := Classical.epsilon_spec (show ∃ x, FDOM (state.regs s) x ∧ tlookup f x = tlookup f v from ⟨v, hdom, rfl⟩)
      have hev : Classical.epsilon (fun x => FDOM (state.regs s) x ∧ tlookup f x = tlookup f v) = v :=
        hinj _ _ trivial trivial he.2
      rw [hev]
      simp [FAPPLY, hv]

/- HOL4: find_name f PERMUTES 𝕌(:num) ⇒ get_var_imm (ri_find_name f ri) (rename_state c f s) = get_var_imm ri s -/
theorem get_var_imm_find_name {α β γ : Type} (f : spt Nat) (ri : reg_imm) (c : β → List (Nat × prog × metadata) → Option (List (word (Fin 8)) × β)) (s : state α β γ) :
    BIJ (tlookup f) UNIV UNIV → get_var_imm (ri_find_name f ri) (rename_state c f s) = get_var_imm ri s := by
  intro h
  cases ri <;> simp [get_var_imm, ri_find_name, get_var_find_name f _ c s h]

/- HOL4: find_name f PERMUTES 𝕌(:num) ⇒ FLOOKUP (rename_state c f s).regs (find_name f k) = FLOOKUP s.regs k -/
theorem FLOOKUP_rename_state_find_name {α β γ : Type} (f : spt Nat) (c : β → List (Nat × prog × metadata) → Option (List (word (Fin 8)) × β)) (s : state α β γ) (k : Nat) :
    BIJ (tlookup f) UNIV UNIV → FLOOKUP (state.regs (rename_state c f s)) (tlookup f k) = FLOOKUP (state.regs s) k := by
  intro h
  exact get_var_find_name f k c s h

/- HOL4: find_name f PERMUTES 𝕌(:num) ⇒
  sh_mem_load (find_name f x) y (rename_state c f s) =
  (FST (sh_mem_load x y s),rename_state c f (SND (sh_mem_load x y s))) -/
theorem sh_mem_load_rename_state {α β γ : Type} (f : spt Nat) (x : Nat) (y : word α) (c : β → List (Nat × prog × metadata) → Option (List (word (Fin 8)) × β)) (s : state α β γ) :
    BIJ (tlookup f) UNIV UNIV →
      sh_mem_load (tlookup f x) y (rename_state c f s) =
        (Prod.fst (sh_mem_load x y s), rename_state c f (Prod.snd (sh_mem_load x y s))) := by
  intro h
  unfold sh_mem_load
  by_cases hd : state.sh_mdomain s y
  · cases hf : ffi.call_FFI s.ffi (ffi.SharedMem ffi.MappedRead) [0#(dimindex (Fin 8))] (word_to_bytes y False) with
    | FFI_final e => simp [rename_state, hd, hf]
    | FFI_return nf bs =>
        simp [rename_state, hd, hf]
        rw [← Aux.M20PartP.map_keys_update_bij (tlookup f) s.regs x
          (.Word (word_of_bytes False (0#(dimindex α)) bs)) h]
  · cases hv : get_var x s with
    | none => simp [rename_state, hd, hv]
    | some q => cases q <;> simp [rename_state, hd, hv]

/- HOL4: find_name f PERMUTES 𝕌(:num) ⇒
  sh_mem_store (find_name f x) y (rename_state c f s) =
  (FST (sh_mem_store x y s),rename_state c f (SND (sh_mem_store x y s))) -/
theorem sh_mem_store_rename_state {α β γ : Type} (f : spt Nat) (x : Nat) (y : word α) (c : β → List (Nat × prog × metadata) → Option (List (word (Fin 8)) × β)) (s : state α β γ) :
    BIJ (tlookup f) UNIV UNIV →
      sh_mem_store (tlookup f x) y (rename_state c f s) =
        (Prod.fst (sh_mem_store x y s), rename_state c f (Prod.snd (sh_mem_store x y s))) := by
  intro h
  unfold sh_mem_store
  rw [get_var_find_name f x c s h]
  by_cases hd : state.sh_mdomain s y
  · cases hv : get_var x s with
    | none => simp [rename_state, hd, hv, get_var_find_name f x c s h]
    | some q =>
      cases q with
      | Word w =>
        cases hf : ffi.call_FFI s.ffi (ffi.SharedMem ffi.MappedWrite) [0#(dimindex (Fin 8))] (word_to_bytes w False ++ word_to_bytes y False) with
        | FFI_final e => simp [rename_state, hd, hv, hf]
        | FFI_return nf bs => simp [rename_state, hd, hv, hf]
      | Loc l1 l2 => simp [rename_state, hd, hv]
  · cases hv : get_var x s with
    | none => simp [rename_state, hd, hv]
    | some q => cases q <;> simp [rename_state, hd, hv]

/- HOL4: find_name f PERMUTES 𝕌(:num) ⇒
  sh_mem_load_byte (find_name f x) y (rename_state c f s) =
  (FST (sh_mem_load_byte x y s),rename_state c f (SND (sh_mem_load_byte x y s))) -/
theorem sh_mem_load_byte_rename_state {α β γ : Type} (f : spt Nat) (x : Nat) (y : word α) (c : β → List (Nat × prog × metadata) → Option (List (word (Fin 8)) × β)) (s : state α β γ) :
    BIJ (tlookup f) UNIV UNIV →
      sh_mem_load_byte (tlookup f x) y (rename_state c f s) =
        (Prod.fst (sh_mem_load_byte x y s), rename_state c f (Prod.snd (sh_mem_load_byte x y s))) := by
  intro h
  unfold sh_mem_load_byte
  by_cases hd : state.sh_mdomain s (HOL.byte_align y)
  · cases hf : ffi.call_FFI s.ffi (ffi.SharedMem ffi.MappedRead) [1#(dimindex (Fin 8))] (word_to_bytes y False) with
    | FFI_final e => simp [rename_state, hd, hf]
    | FFI_return nf bs =>
        simp [rename_state, hd, hf]
        rw [← Aux.M20PartP.map_keys_update_bij (tlookup f) s.regs x
          (.Word (word_of_bytes False (0#(dimindex α)) bs)) h]
  · simp [rename_state, hd]

/- HOL4: find_name f PERMUTES 𝕌(:num) ⇒
  sh_mem_store_byte (find_name f x) y (rename_state c f s) =
  (FST (sh_mem_store_byte x y s),rename_state c f (SND (sh_mem_store_byte x y s))) -/
theorem sh_mem_store_byte_rename_state {α β γ : Type} (f : spt Nat) (x : Nat) (y : word α) (c : β → List (Nat × prog × metadata) → Option (List (word (Fin 8)) × β)) (s : state α β γ) :
    BIJ (tlookup f) UNIV UNIV →
      sh_mem_store_byte (tlookup f x) y (rename_state c f s) =
        (Prod.fst (sh_mem_store_byte x y s), rename_state c f (Prod.snd (sh_mem_store_byte x y s))) := by
  intro h
  unfold sh_mem_store_byte
  rw [get_var_find_name f x c s h]
  by_cases hd : state.sh_mdomain s (HOL.byte_align y)
  · cases hv : get_var x s with
    | none => simp [rename_state, hd, hv]
    | some q =>
      cases q with
      | Word w =>
        cases hf : ffi.call_FFI s.ffi (ffi.SharedMem ffi.MappedWrite) [1#(dimindex (Fin 8))]
          (HOL.get_byte (0#(dimindex α)) w False :: word_to_bytes y False) with
        | FFI_final e => simp [rename_state, hd, hv, hf]
        | FFI_return nf bs => simp [rename_state, hd, hv, hf]
      | Loc l1 l2 => simp [rename_state, hd, hv]
  · cases hv : get_var x s with
    | none => simp [rename_state, hd, hv]
    | some q => cases q <;> simp [rename_state, hd, hv]

/- HOL4: find_name f PERMUTES 𝕌(:num) ⇒
  sh_mem_load16 (find_name f x) y (rename_state c f s) =
  (FST (sh_mem_load16 x y s),rename_state c f (SND (sh_mem_load16 x y s))) -/
theorem sh_mem_load16_rename_state {α β γ : Type} (f : spt Nat) (x : Nat) (y : word α) (c : β → List (Nat × prog × metadata) → Option (List (word (Fin 8)) × β)) (s : state α β γ) :
    BIJ (tlookup f) UNIV UNIV →
      sh_mem_load16 (tlookup f x) y (rename_state c f s) =
        (Prod.fst (sh_mem_load16 x y s), rename_state c f (Prod.snd (sh_mem_load16 x y s))) := by
  intro h
  unfold sh_mem_load16
  by_cases hd : state.sh_mdomain s (HOL.byte_align y)
  · cases hf : ffi.call_FFI s.ffi (ffi.SharedMem ffi.MappedRead) [2#(dimindex (Fin 8))] (word_to_bytes y False) with
    | FFI_final e => simp [rename_state, hd, hf]
    | FFI_return nf bs =>
        simp [rename_state, hd, hf]
        rw [← Aux.M20PartP.map_keys_update_bij (tlookup f) s.regs x
          (.Word (word_of_bytes False (0#(dimindex α)) bs)) h]
  · simp [rename_state, hd]

/- HOL4: find_name f PERMUTES 𝕌(:num) ⇒
  sh_mem_store16 (find_name f x) y (rename_state c f s) =
  (FST (sh_mem_store16 x y s),rename_state c f (SND (sh_mem_store16 x y s))) -/
theorem sh_mem_store16_rename_state {α β γ : Type} (f : spt Nat) (x : Nat) (y : word α) (c : β → List (Nat × prog × metadata) → Option (List (word (Fin 8)) × β)) (s : state α β γ) :
    BIJ (tlookup f) UNIV UNIV →
      sh_mem_store16 (tlookup f x) y (rename_state c f s) =
        (Prod.fst (sh_mem_store16 x y s), rename_state c f (Prod.snd (sh_mem_store16 x y s))) := by
  intro h
  unfold sh_mem_store16
  rw [get_var_find_name f x c s h]
  by_cases hd : state.sh_mdomain s (HOL.byte_align y)
  · cases hv : get_var x s with
    | none => simp [rename_state, hd, hv]
    | some q =>
      cases q with
      | Word w =>
        cases hf : ffi.call_FFI s.ffi (ffi.SharedMem ffi.MappedWrite) [2#(dimindex (Fin 8))]
          ((word_to_bytes w False).take 2 ++ word_to_bytes y False) with
        | FFI_final e => simp [rename_state, hd, hv, hf]
        | FFI_return nf bs => simp [rename_state, hd, hv, hf]
      | Loc l1 l2 => simp [rename_state, hd, hv]
  · cases hv : get_var x s with
    | none => simp [rename_state, hd, hv]
    | some q => cases q <;> simp [rename_state, hd, hv]

/- HOL4: find_name f PERMUTES 𝕌(:num) ⇒
  sh_mem_load32 (find_name f x) y (rename_state c f s) =
  (FST (sh_mem_load32 x y s),rename_state c f (SND (sh_mem_load32 x y s))) -/
theorem sh_mem_load32_rename_state {α β γ : Type} (f : spt Nat) (x : Nat) (y : word α) (c : β → List (Nat × prog × metadata) → Option (List (word (Fin 8)) × β)) (s : state α β γ) :
    BIJ (tlookup f) UNIV UNIV →
      sh_mem_load32 (tlookup f x) y (rename_state c f s) =
        (Prod.fst (sh_mem_load32 x y s), rename_state c f (Prod.snd (sh_mem_load32 x y s))) := by
  intro h
  unfold sh_mem_load32
  by_cases hd : state.sh_mdomain s (HOL.byte_align y)
  · cases hf : ffi.call_FFI s.ffi (ffi.SharedMem ffi.MappedRead) [4#(dimindex (Fin 8))] (word_to_bytes y False) with
    | FFI_final e => simp [rename_state, hd, hf]
    | FFI_return nf bs =>
        simp [rename_state, hd, hf]
        rw [← Aux.M20PartP.map_keys_update_bij (tlookup f) s.regs x
          (.Word (word_of_bytes False (0#(dimindex α)) bs)) h]
  · simp [rename_state, hd]

/- HOL4: find_name f PERMUTES 𝕌(:num) ⇒
  sh_mem_store32 (find_name f x) y (rename_state c f s) =
  (FST (sh_mem_store32 x y s),rename_state c f (SND (sh_mem_store32 x y s))) -/
theorem sh_mem_store32_rename_state {α β γ : Type} (f : spt Nat) (x : Nat) (y : word α) (c : β → List (Nat × prog × metadata) → Option (List (word (Fin 8)) × β)) (s : state α β γ) :
    BIJ (tlookup f) UNIV UNIV →
      sh_mem_store32 (tlookup f x) y (rename_state c f s) =
        (Prod.fst (sh_mem_store32 x y s), rename_state c f (Prod.snd (sh_mem_store32 x y s))) := by
  intro h
  unfold sh_mem_store32
  rw [get_var_find_name f x c s h]
  by_cases hd : state.sh_mdomain s (HOL.byte_align y)
  · cases hv : get_var x s with
    | none => simp [rename_state, hd, hv]
    | some q =>
      cases q with
      | Word w =>
        cases hf : ffi.call_FFI s.ffi (ffi.SharedMem ffi.MappedWrite) [4#(dimindex (Fin 8))]
          ((word_to_bytes w False).take 4 ++ word_to_bytes y False) with
        | FFI_final e => simp [rename_state, hd, hv, hf]
        | FFI_return nf bs => simp [rename_state, hd, hv, hf]
      | Loc l1 l2 => simp [rename_state, hd, hv]
  · cases hv : get_var x s with
    | none => simp [rename_state, hd, hv]
    | some q => cases q <;> simp [rename_state, hd, hv]

/- HOL4: find_name f PERMUTES 𝕌(:num) ⇒
  sh_mem_op op (find_name f r) a (rename_state c f s) =
  (FST (sh_mem_op op r a s),rename_state c f (SND (sh_mem_op op r a s))) -/
theorem sh_mem_op_rename_store {α β γ : Type} (f : spt Nat) (op : memop) (r : Nat) (a : word α) (c : β → List (Nat × prog × metadata) → Option (List (word (Fin 8)) × β)) (s : state α β γ) :
    BIJ (tlookup f) UNIV UNIV →
      sh_mem_op op (tlookup f r) a (rename_state c f s) =
        (Prod.fst (sh_mem_op op r a s), rename_state c f (Prod.snd (sh_mem_op op r a s))) := by
  intro h
  cases op with
  | Load => exact sh_mem_load_rename_state f r a c s h
  | Store => exact sh_mem_store_rename_state f r a c s h
  | Load8 => exact sh_mem_load_byte_rename_state f r a c s h
  | Store8 => exact sh_mem_store_byte_rename_state f r a c s h
  | Load16 => exact sh_mem_load16_rename_state f r a c s h
  | Store16 => exact sh_mem_store16_rename_state f r a c s h
  | Load32 => exact sh_mem_load32_rename_state f r a c s h
  | Store32 => exact sh_mem_store32_rename_state f r a c s h

/- HOL4: prog_comp f = (λ(x,y). (x,(comp f ## I) y)) -/
theorem prog_comp_eta {β α : Type} (f : spt Nat) :
    (prog_comp f : α × prog × β → α × prog × β) = fun (x, y) => (x, PAIR_MAP (comp f) I y) := by
  funext ⟨x, y⟩
  cases y with
  | mk p md => rfl

/- HOL4: find_name f PERMUTES 𝕌(:num) ⇒
  find_code (dest_find_name f dest) (rename_state c f s).regs (rename_state c f s).code =
  OPTION_MAP (comp f) (find_code dest s.regs s.code) -/
theorem find_code_rename_state {α β γ : Type} (f : spt Nat) (dest : Nat ⊕ Nat) (c : β → List (Nat × prog × metadata) → Option (List (word (Fin 8)) × β)) (s : state α β γ) :
    BIJ (tlookup f) UNIV UNIV →
      find_code (dest_find_name f dest) (state.regs (rename_state c f s)) (state.code (rename_state c f s)) =
        OPTION_MAP (comp f) (find_code dest (state.regs s) (state.code s)) := by
  intro h
  have L (n : Nat) : (lookup n (rename_state c f s).code).map Prod.fst =
      ((lookup n s.code).map Prod.fst).map (comp f) := by
    simp [rename_state, Aux.M20PartP.codeLookup, Function.comp_def]
  cases dest with
  | inl n => exact L n
  | inr i =>
    simp only [find_code, dest_find_name, FLOOKUP_rename_state_find_name f c s i h, OPTION_MAP]
    split
    · exact L _
    · rfl

/- HOL4: find_name f PERMUTES 𝕌(:num) ⇒ rename_state c f (set_var x y z) = set_var (find_name f x) y (rename_state c f z) -/
theorem set_var_find_name {α β γ : Type} (f : spt Nat) (c : β → List (Nat × prog × metadata) → Option (List (word (Fin 8)) × β)) (x : Nat) (y : word_loc α) (z : state α β γ) :
    BIJ (tlookup f) UNIV UNIV → rename_state c f (set_var x y z) = set_var (tlookup f x) y (rename_state c f z) := by
  intro h
  simp [rename_state, set_var, Aux.M20PartP.map_keys_update_bij (tlookup f) z.regs x y h]

/- HOL4: rename_state c f (set_fp_var x y z) = set_fp_var x y (rename_state c f z) -/
theorem set_fp_var_find_name {α β γ : Type} (c : β → List (Nat × prog × metadata) → Option (List (word (Fin 8)) × β)) (f : spt Nat) (x : Nat) (y : word (Fin 64)) (z : state α β γ) :
    rename_state c f (set_fp_var x y z) = set_fp_var x y (rename_state c f z) := by
  simp [rename_state, set_fp_var]

/- HOL4: find_name f PERMUTES 𝕌(:num) ⇒
  inst (inst_find_name f i) (rename_state c f s) = OPTION_MAP (rename_state c f) (inst i s) -/
theorem inst_rename {α β γ : Type} (f : spt Nat) (i : asm.inst) (c : β → List (Nat × prog × metadata) → Option (List (word (Fin 8)) × β)) (s : state α β γ) :
    BIJ (tlookup f) UNIV UNIV →
      stackSem.inst (inst_find_name f i) (rename_state c f s) = OPTION_MAP (rename_state c f) (stackSem.inst i s) := by
  intro h
  exact Aux.M20PartP.instMap (f := f) (R := rename_state c f)
    ⟨h, fun v u => get_var_find_name f v c u h, fun v w u => set_var_find_name f c v w u h,
      fun _ _ => rfl, set_fp_var_find_name c f, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun _ _ => rfl⟩ i s

/- HOL4: MAP FST (compile f c) = MAP FST c -/
theorem MAP_FST_compile {α β : Type} (f : spt Nat) (c : List (α × prog × β)) :
    MAP Prod.fst (compile f c) = MAP Prod.fst c := by
  simp [compile, prog_comp]

/- HOL4: domain (rename_state c f s).code = domain s.code -/
theorem domain_rename_state_code {α β γ : Type} (c : β → List (Nat × prog × metadata) → Option (List (word (Fin 8)) × β)) (f : spt Nat) (s : state α β γ) :
    domain (state.code (rename_state c f s)) = domain (state.code s) := by
  funext n
  simp only [rename_state, Aux.domain_iff, Aux.M20PartP.codeLookup]
  cases lookup n s.code <;> simp

/- HOL4: comp f (STOP (Loop c1)) = STOP (Loop (comp f c1)) -/
theorem comp_STOP_Loop (f : spt Nat) (c1 : prog) : comp f (STOP (Loop c1)) = STOP (Loop (comp f c1)) := by
  simp [STOP, comp]

/- HOL4: ∀f p. get_labels (comp f p) = get_labels p -/
theorem get_labels_comp (f : spt Nat) (p : prog) : get_labels (comp f p) = get_labels p := by
  cases h : p <;> try rfl
  case Seq a b => simp only [comp, get_labels, get_labels_comp f a, get_labels_comp f b]
  case If _ _ _ a b => simp only [comp, get_labels, get_labels_comp f a, get_labels_comp f b]
  case Loop a => simp only [comp, get_labels, get_labels_comp f a]
  case Call ret dest exc =>
    rcases ret with _ | ⟨a,i,x,y⟩
    · rcases exc with _ | ⟨b,u,v⟩ <;> simp [comp, get_labels]
    rcases exc with _ | ⟨b,u,v⟩
    · simp only [comp, get_labels, get_labels_comp f a]
    · simp only [comp, get_labels, get_labels_comp f a, get_labels_comp f b]
  case ShMemOp _ _ addr => cases addr <;> simp [comp, get_labels]
  all_goals simp [comp, get_labels]
termination_by stackLang.prog_size p
decreasing_by all_goals subst_vars <;> simp [stackLang.prog_size] <;> omega

/- HOL4: loc_check (rename_state c f s).code (l1,l2) ⇔ loc_check s.code (l1,l2) -/
theorem loc_check_rename_state {γ β α : Type} (c : β → List (Nat × prog × metadata) → Option (List (word (Fin 8)) × β)) (f : spt Nat) (s : state α β γ) (l1 : Nat) (l2 : Nat) :
    loc_check (state.code (rename_state c f s)) (l1, l2) = loc_check (state.code s) (l1, l2) := by
  unfold loc_check
  rw [domain_rename_state_code]
  congr 1
  apply propext
  apply exists_congr
  intro n
  simp only [rename_state, Aux.M20PartP.codeLookup]
  cases lookup n s.code <;> simp [get_labels_comp]

/- HOL4: lookup n (rename_state c f s).code = OPTION_MAP (comp f ## I) (lookup n s.code) -/
theorem lookup_rename_state_code {α β γ : Type} (n : Nat) (c : β → List (Nat × prog × metadata) → Option (List (word (Fin 8)) × β)) (f : spt Nat) (s : state α β γ) :
    lookup n (state.code (rename_state c f s)) = OPTION_MAP (PAIR_MAP (comp f) I) (lookup n (state.code s)) := by
  change lookup n (fromAList (compile f (sptree.toAList (state.code s)))) = _
  rw [Aux.lookup_fromAList]
  rw [← Aux.M12PartC.alookup_toAList (state.code s) n]
  unfold compile
  generalize hl : sptree.toAList (state.code s) = l
  induction l with
  | nil => simp [ALOOKUP]
  | cons a l ih =>
      rcases a with ⟨k, v⟩
      by_cases e : n = k
      · simp [ALOOKUP, e, prog_comp]
      · simp [ALOOKUP, e, ih, prog_comp]

/- HOL4: ∀p s r t.
    evaluate (p,s) = (r,t) ∧ find_name f PERMUTES 𝕌(:num) ∧ ¬s.use_alloc ∧ ¬s.use_store ∧ ¬s.use_stack ∧ s.compile = (λcfg. c cfg ∘ compile f) ⇒
    evaluate (comp f p,rename_state c f s) = (r,rename_state c f t) -/
theorem comp_correct {γ β α : Type} (f : spt Nat) (c : β → List (Nat × prog × metadata) → Option (List (word (Fin 8)) × β)) (p : prog) (s : state α β γ) (r : Option (result α)) (t : state α β γ) :
    (evaluate (p, s) = (r, t) ∧
        BIJ (tlookup f) UNIV UNIV ∧
          ¬state.use_alloc s = true ∧
            ¬state.use_store s = true ∧ ¬state.use_stack s = true ∧ state.compile s = fun cfg => c cfg ∘ compile f) →
      evaluate (comp f p, rename_state c f s) = (r, rename_state c f t) := by
  rintro ⟨ev,bij,ha,ho,hs,hc⟩
  let L : Aux.M20PartP.Laws α γ c f := {
    bij := bij
    get := fun v u => get_var_find_name f v c u bij
    put := fun v w u => set_var_find_name f c v w u bij
    ins := fun i u => inst_rename f i c u bij
    shm := fun op r a u => sh_mem_op_rename_store f op r a c u bij
    loc := fun u a b => loc_check_rename_state c f u a b
    find := fun d u => find_code_rename_state f d c u bij }
  have e := Aux.M20PartP.whole L p s ⟨ha,ho,hs,hc⟩
  unfold Aux.M20PartP.Sim Aux.M20PartP.post at e
  rw [ev] at e
  exact e

/- HOL4: find_name f PERMUTES 𝕌(:num) ∧ ¬s.use_alloc ∧ ¬s.use_store ∧ ¬s.use_stack ∧ s.compile = (λcfg. c cfg ∘ compile f) ⇒
  semantics start (rename_state c f s) = semantics start s -/
theorem compile_semantics {α β γ : Type} (f : spt Nat) (s : state α β γ) (c : β → List (Nat × prog × metadata) → Option (List (word (Fin 8)) × β)) (start : Nat) :
    (BIJ (tlookup f) UNIV UNIV ∧
        ¬state.use_alloc s = true ∧
          ¬state.use_store s = true ∧ ¬state.use_stack s = true ∧ state.compile s = fun cfg => c cfg ∘ compile f) →
      semantics start (rename_state c f s) = semantics start s := by
  rintro ⟨bij,ha,ho,hs,hc⟩
  let p := prog.Call none (.inl start) none
  have run (k : Nat) :
      evaluate (p, {rename_state c f s with clock := k}) =
        ((evaluate (p,{s with clock := k})).1,
          rename_state c f (evaluate (p,{s with clock := k})).2) := by
    have e := comp_correct f c p {s with clock := k} _ _ ⟨(Prod.eta _).symm,bij,ha,ho,hs,hc⟩
    rw [show comp f p = p by simp [p, comp, dest_find_name], rename_state_with_clock] at e
    exact e
  have proj (u : state α β γ) : (rename_state c f u).ffi = u.ffi := rfl
  have norm (z : Option (result α) × state α β γ) (P : result α → ffi.outcome → Prop)
      (res : behaviour) :
      (∃ t r o, z = (some r,t) ∧ P r o ∧ res = ffi.Terminate o t.ffi.io_events) ↔
      (∃ r o, z.1 = some r ∧ P r o ∧ res = ffi.Terminate o z.2.ffi.io_events) := by
    constructor
    · rintro ⟨t,r,o,rfl,h⟩
      exact ⟨r,o,rfl,h⟩
    · rintro ⟨r,o,e,h⟩
      exact ⟨z.2,r,o,by rw [← e],h⟩
  unfold p at run
  generalize rename_state c f s = u at run ⊢
  dsimp only at run
  unfold semantics
  simp only [norm]
  simp only [run, proj]

/- HOL4: ∀s t.
    find_name f PERMUTES 𝕌(:num) ∧ rename_state t.compile f s = t ∧ s.compile = (λc. t.compile c ∘ compile f) ∧ ¬s.use_alloc ∧ ¬s.use_store ∧ ¬s.use_stack ⇒
    semantics start t = semantics start s -/
theorem compile_semantics_alt {γ β α : Type} (f : spt Nat) (start : Nat) (s : state α β γ) (t : state α β γ) :
    BIJ (tlookup f) UNIV UNIV ∧
        rename_state (state.compile t) f s = t ∧
          (state.compile s = fun c => state.compile t c ∘ compile f) ∧
            ¬state.use_alloc s = true ∧ ¬state.use_store s = true ∧ ¬state.use_stack s = true →
      semantics start t = semantics start s := by
  rintro ⟨bij, eq, cfg, ha, hs, hk⟩
  exact (congrArg (semantics start) eq.symm).trans
    (compile_semantics f s t.compile start ⟨bij, ha, hs, hk, cfg⟩)

/- HOL4: ¬s.use_alloc ∧ ¬s.use_store ∧ ¬s.use_stack ∧ find_name f PERMUTES 𝕌(:num) ∧ ALL_DISTINCT (MAP FST code) ∧
  s.code = fromAList (compile f code) ∧ s.compile_oracle = (I ## compile f ## I) ∘ oracle ⇒
  semantics start s = semantics start (make_init f (fromAList code) oracle s) -/
theorem make_init_semantics {α β γ : Type} (s : state α β γ) (f : spt Nat) (code : List (Nat × prog × metadata)) (oracle : Nat → β × List (Nat × prog × metadata) × List (word α)) (start : Nat) :
    ¬state.use_alloc s = true ∧
        ¬state.use_store s = true ∧
          ¬state.use_stack s = true ∧
            BIJ (tlookup f) UNIV UNIV ∧
              ALL_DISTINCT (MAP Prod.fst code) ∧
                state.code s = fromAList (compile f code) ∧
                  state.compile_oracle s = PAIR_MAP I (PAIR_MAP (compile f) I) ∘ oracle →
      semantics start s = semantics start (make_init f (fromAList code) oracle s) := by
  rintro ⟨ha, hs, hk, bij, _, hc, ho⟩
  refine compile_semantics_alt f start _ s ⟨bij, ?_, rfl, ha, hs, hk⟩
  let u := make_init f (fromAList code) oracle s
  have regs : (rename_state s.compile f u).regs = s.regs := by
    apply Aux.fmap_ext
    intro i
    obtain ⟨j, _, rfl⟩ := bij.2.2 i trivial
    exact (get_var_find_name f j s.compile u bij).trans
      (misc.BIJ_FLOOKUP_MAP_KEYS (tlookup f) s.regs j bij)
  have save : (rename_state s.compile f u).ffi_save_regs = s.ffi_save_regs := by
    have inv (i : Nat) : tlookup f (LINV (tlookup f) UNIV i) = i := by
      obtain ⟨j, hj, e⟩ := bij.2.2 i trivial
      have hi : IMAGE (tlookup f) UNIV i := ⟨j, e.symm, hj⟩
      simp only [LINV, LINV_OPT, if_pos hi, THE]
      exact (Classical.epsilon_spec (show ∃ k, UNIV k ∧ tlookup f k = i from ⟨j, hj, e⟩)).2
    funext i
    apply propext
    constructor
    · rintro ⟨j, rfl, k, rfl, h⟩
      rwa [inv]
    · intro h
      exact ⟨_, (inv i).symm, i, rfl, h⟩
  have codes : (rename_state s.compile f u).code = s.code := by
    rw [hc]
    apply Aux.M3PartA.tree_eq_of_lookup (Aux.M12PartC.wf_fromAList _) (Aux.M12PartC.wf_fromAList _)
    intro n
    simp only [Aux.lookup_fromAList, compile, Aux.M20PartR.lookupProg,
      Aux.M12PartC.alookup_toAList]
    exact congrArg _ (Aux.lookup_fromAList code n)
  change (rename_state s.compile f u) = s
  simp only [rename_state, u, make_init] at regs save codes ⊢
  rw [regs, save, codes, ← ho]

/- HOL4: ∀f p. extract_labels p = extract_labels (comp f p) -/
theorem stack_names_lab_pres (f : spt Nat) (p : prog) : extract_labels p = extract_labels (comp f p) := by
  exact Aux.M20PartR.labels f p

/- HOL4: names_ok f c.reg_count c.avoid_regs ⇒ ∀n. reg_name n c ⇒ reg_ok (find_name f n) c -/
theorem names_ok_imp (f : spt Nat) (c : asm_config) :
    names_ok f (asm_config.reg_count c) (asm_config.avoid_regs c) → ∀ (n : Nat), reg_name n c → reg_ok (tlookup f n) c := by
  intro h n hn
  apply (Aux.EVERY_iff _ _).mp h.2
  rw [Aux.GENLIST_eq]
  exact List.mem_map.mpr ⟨n, List.mem_range.mpr hn, rfl⟩

/- HOL4: names_ok f c.reg_count c.avoid_regs ∧ n ≠ n' ∧ reg_name n c ∧ reg_name n' c ⇒ find_name f n ≠ find_name f n' -/
theorem names_ok_imp2 (f : spt Nat) (c : asm_config) (n : Nat) (n' : Nat) :
    names_ok f (asm_config.reg_count c) (asm_config.avoid_regs c) ∧ ¬n = n' ∧ reg_name n c ∧ reg_name n' c →
      ¬tlookup f n = tlookup f n' := by
  rintro ⟨h, ne, hn, hn'⟩
  have hd := h.1
  rw [Aux.GENLIST_eq, Aux.ALL_DISTINCT_iff, List.nodup_iff_pairwise_ne,
    List.pairwise_iff_getElem] at hd
  unfold reg_name at hn hn'
  rcases Nat.lt_or_gt_of_ne ne with lt | gt
  · have hlt := hd n n' (by simpa) (by simpa) lt
    rw [List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_range] at hlt
    exact hlt
  · have hgt := hd n' n (by simpa) (by simpa) gt
    rw [List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_range] at hgt
    exact Ne.symm hgt

/- HOL4: ∀f p. stack_asm_name c p ∧ names_ok f c.reg_count c.avoid_regs ∧ fixed_names f c ⇒ stack_asm_ok c (comp f p) -/
theorem stack_names_comp_stack_asm_ok (c : asm_config) (f : spt Nat) (p : prog) :
    stack_asm_name c p ∧ names_ok f (asm_config.reg_count c) (asm_config.avoid_regs c) ∧ fixed_names f c →
      stack_asm_ok c (comp f p) := by
  rintro ⟨h, names, fixed⟩
  exact Aux.M20PartR.assembly (names_ok_imp f c names)
    (fun {_ _} hn hm ne => names_ok_imp2 f c _ _ ⟨names, ne, hn, hm⟩) fixed p h

/- HOL4: EVERY (λ(n,p,md). stack_asm_name c p) prog ∧ names_ok f c.reg_count c.avoid_regs ∧ fixed_names f c ⇒
  EVERY (λ(n,p,md). stack_asm_ok c p) (compile f prog) -/
theorem stack_names_stack_asm_ok {α β : Type} (c : asm_config) (prog : List (α × stackLang.prog × β)) (f : spt Nat) :
    EVERY (fun (_, (p, _)) => stack_asm_name c p) prog ∧
        names_ok f (asm_config.reg_count c) (asm_config.avoid_regs c) ∧ fixed_names f c →
      EVERY (fun (_, (p, _)) => stack_asm_ok c p) (compile f prog) := by
  rintro ⟨h, names, fixed⟩
  apply (Aux.EVERY_iff _ _).mpr
  intro x hx
  obtain ⟨⟨n, p, md⟩, hp, rfl⟩ := List.mem_map.mp hx
  exact stack_names_comp_stack_asm_ok c f p ⟨(Aux.EVERY_iff _ _).mp h _ hp, names, fixed⟩

/- HOL4: compile f p = p' ∧ EVERY (λp. call_args p 1 2 3 4 0) (MAP (FST ∘ SND) p) ⇒
  EVERY (λp. call_args p (find_name f 1) (find_name f 2) (find_name f 3) (find_name f 4) (find_name f 0))
    (MAP (FST ∘ SND) p') -/
theorem stack_names_call_args {α β : Type} (f : spt Nat) (p : List (α × prog × β)) (p' : List (α × prog × β)) :
    compile f p = p' ∧ EVERY (fun p => call_args p 1 2 3 4 0) (MAP (Prod.fst ∘ Prod.snd) p) →
      EVERY (fun p => call_args p (tlookup f 1) (tlookup f 2) (tlookup f 3) (tlookup f 4) (tlookup f 0))
        (MAP (Prod.fst ∘ Prod.snd) p') := by
  rintro ⟨rfl, h⟩
  apply (Aux.EVERY_iff _ _).mpr
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  obtain ⟨⟨n, q, md⟩, hq, rfl⟩ := List.mem_map.mp hy
  apply Aux.M20PartR.args f q
  exact (Aux.EVERY_iff _ _).mp h q (List.mem_map.mpr ⟨(n, q, md), hq, rfl⟩)

end stack_namesProof
