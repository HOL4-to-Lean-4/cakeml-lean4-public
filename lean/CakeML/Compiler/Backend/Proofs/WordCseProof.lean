import CakeML.Compiler.Backend.Semantics.WordProps
import CakeML.Compiler.Backend.WordCse
import CakeML.Aux.M13PartE.Syntax
import CakeML.Aux.M13PartE.Sem
import CakeML.Aux.M13PartF.Knowledge
import CakeML.Aux.M13PartF.Writes

open Classical
noncomputable section

namespace word_cseProof
open HOL wordLang wordSem word_cse misc
open asm (inst arith memop)
open stackLang (store_name)
open wordProps
open wordConvs

/- HOL4: in_names_set (a:arith) tc ⇔
   EVERY (λr. lookup r tc = SOME r) (arithReads a) -/
def in_names_set (a : arith) (tc : HOL.num_map Nat) : Prop :=
  HOL.EVERY (fun r => sptree.lookup r tc = some r) (arithReads a)

/- HOL4: wf_data (data:knowledge) ⇔
   (∀r v. lookup r data.to_canonical = SOME v ⇒
      lookup v data.to_canonical = SOME v ∧ ODD r ∧ ODD v) ∧
   (∀r v. lookup r data.to_latest = SOME v ⇒
      r ∈ domain data.to_canonical ∧ v ∈ domain data.to_canonical) ∧
   (∀k v. balanced_map$lookup listCmp k data.instrs_mem = SOME v ⇒
      lookup v data.to_canonical = SOME v) ∧
   (∀a v. balanced_map$lookup listCmp (instToNumList (Arith a : inst)) data.instrs_mem = SOME v ⇒
      in_names_set a data.to_canonical ∧ can_mem_arith a) ∧
   (∀op src v. balanced_map$lookup listCmp (OpCurrHeapToNumList op src) data.instrs_mem = SOME v ⇒
      lookup src data.to_canonical = SOME src) ∧
   (∀x v. ALOOKUP data.gets_mem x = SOME v ⇒ lookup v data.to_canonical = SOME v) ∧
   ALL_DISTINCT (MAP FST data.gets_mem) ∧ invariant listCmp data.instrs_mem ∧
   (∀k v. balanced_map$lookup listCmp k data.loads_mem = SOME v ⇒
      lookup v data.to_canonical = SOME v) ∧
   (∀op a ofs v. balanced_map$lookup listCmp (loadToNumList op a ofs) data.loads_mem = SOME v ⇒
      lookup a data.to_canonical = SOME a) ∧ invariant listCmp data.loads_mem -/
def wf_data (data : knowledge) : Prop :=
  (∀ r v, sptree.lookup r data.to_canonical = some v →
    sptree.lookup v data.to_canonical = some v ∧ ODD r ∧ ODD v) ∧
  (∀ r v, sptree.lookup r data.to_latest = some v →
    sptree.domain data.to_canonical r ∧ sptree.domain data.to_canonical v) ∧
  (∀ k v, balanced_map.lookup listCmp k data.instrs_mem = some v →
    sptree.lookup v data.to_canonical = some v) ∧
  (∀ a v, balanced_map.lookup listCmp (instToNumList (.Arith a)) data.instrs_mem = some v →
    in_names_set a data.to_canonical ∧ can_mem_arith a) ∧
  (∀ op src v, balanced_map.lookup listCmp (OpCurrHeapToNumList op src) data.instrs_mem = some v →
    sptree.lookup src data.to_canonical = some src) ∧
  (∀ x v, HOL.ALOOKUP data.gets_mem x = some v →
    sptree.lookup v data.to_canonical = some v) ∧
  HOL.ALL_DISTINCT (data.gets_mem.map Prod.fst) ∧
  balanced_map.invariant listCmp data.instrs_mem ∧
  (∀ k v, balanced_map.lookup listCmp k data.loads_mem = some v →
    sptree.lookup v data.to_canonical = some v) ∧
  (∀ op a ofs v, balanced_map.lookup listCmp (loadToNumList op a ofs) data.loads_mem = some v →
    sptree.lookup a data.to_canonical = some a) ∧
  balanced_map.invariant listCmp data.loads_mem

/- HOL4: sem_inv (data:knowledge) (s:('a,'c,'ffi) wordSem$state) ⇔
   (∀r v. lookup r data.to_canonical = SOME v ⇒ get_var r s = get_var v s) ∧
   (∀r v. lookup r data.to_latest = SOME v ⇒ get_var r s = get_var v s) ∧
   (∀n c v. balanced_map$lookup listCmp (instToNumList (Const n c)) data.instrs_mem = SOME v ⇒
      lookup v s.locals = SOME (Word (i2w c))) ∧
   (∀a v. balanced_map$lookup listCmp (instToNumList (Arith a : inst)) data.instrs_mem = SOME v ⇒
      ∃w. get_var v s = SOME w ∧ evaluate (Inst (Arith a),s) = (NONE,set_var (firstRegOfArith a) w s)) ∧
   (∀op src v. balanced_map$lookup listCmp (OpCurrHeapToNumList op src) data.instrs_mem = SOME v ⇒
      ∃w. word_exp s (Op op [Var src; Lookup CurrHeap]) = SOME w ∧ get_var v s = SOME w) ∧
   (∀l v. balanced_map$lookup listCmp [48;l] data.instrs_mem = SOME v ⇒
      lookup v s.locals = SOME (Loc l 0)) ∧
   (∀x v. ALOOKUP data.gets_mem x = SOME v ⇒
      ∃w. FLOOKUP s.store x = SOME w ∧ get_var v s = SOME w) ∧
   ∀op a ofs v. ¬is_store op ∧ balanced_map$lookup listCmp (loadToNumList op a ofs) data.loads_mem = SOME v ⇒
      ∃w. get_var v s = SOME w ∧ ∀r. evaluate (Inst (Mem op r (Addr a ofs)),s) =
        (NONE,set_var r w s) -/
def sem_inv {α C F : Type} (data : knowledge) (s : wordSem.state α C F) : Prop :=
  (∀ r v, sptree.lookup r data.to_canonical = some v →
    get_var r s = get_var v s) ∧
  (∀ r v, sptree.lookup r data.to_latest = some v →
    get_var r s = get_var v s) ∧
  (∀ n c v, balanced_map.lookup listCmp (instToNumList (.Const n c)) data.instrs_mem = some v →
    sptree.lookup v s.locals = some (.Word (HOL.i2w c))) ∧
  (∀ a v, balanced_map.lookup listCmp (instToNumList (.Arith a)) data.instrs_mem = some v →
    ∃ w, get_var v s = some w ∧
      evaluate (.Inst (.Arith a), s) = (none, set_var (firstRegOfArith a) w s)) ∧
  (∀ op src v, balanced_map.lookup listCmp (OpCurrHeapToNumList op src) data.instrs_mem = some v →
    ∃ w, word_exp s (.Op op [.Var src, .Lookup .CurrHeap]) = some w ∧ get_var v s = some w) ∧
  (∀ l v, balanced_map.lookup listCmp [48, l] data.instrs_mem = some v →
    sptree.lookup v s.locals = some (.Loc l 0)) ∧
  (∀ x v, HOL.ALOOKUP data.gets_mem x = some v →
    ∃ w, HOL.FLOOKUP s.store x = some w ∧ get_var v s = some w) ∧
  (∀ op a ofs v, ¬ is_store op →
    balanced_map.lookup listCmp (loadToNumList op a ofs) data.loads_mem = some v →
    ∃ w, get_var v s = some w ∧
      ∀ r, evaluate (.Inst (.Mem op r (.Addr a ofs)), s) =
        (none, set_var r w s))

/- HOL4: data_inv data s ⇔ wf_data data ∧ sem_inv data s -/
def data_inv {α C F : Type} (data : knowledge) (s : wordSem.state α C F) : Prop :=
  wf_data data ∧ sem_inv data s

/- HOL4: ∀data r s. data_inv data s ⇒ get_var (canonicalRegs data r) s = get_var r s -/
theorem canonicalRegs_correct {α C F : Type} (data : knowledge) (r : Nat) (s : wordSem.state α C F) : data_inv data s → get_var (canonicalRegs data r) s = get_var r s := by
  intro h
  unfold canonicalRegs misc.lookup_any get_var
  cases hl : sptree.lookup r data.to_canonical with
  | none => simp [hl]
  | some v => simpa [hl] using h.2.1 r v hl |>.symm
/- HOL4: ∀a data r s. data_inv data s ⇒ get_var (canonicalRegs' a data r) s = get_var r s -/
theorem canonicalRegs'_correct {α C F : Type} (a : Nat) (data : knowledge) (r : Nat) (s : wordSem.state α C F) : data_inv data s → get_var (canonicalRegs' a data r) s = get_var r s := by
  intro h
  dsimp [canonicalRegs']
  split <;> rename_i hn
  · simpa [hn] using (canonicalRegs_correct data r s h)
  · simpa using (canonicalRegs_correct data r s h)
/- HOL4: ∀data r s. data_inv data s ⇒ lookup (canonicalRegs data r) s.locals = lookup r s.locals -/
theorem canonicalRegs_correct_bis {α C F : Type} (data : knowledge) (r : Nat) (s : wordSem.state α C F) : data_inv data s → sptree.lookup (canonicalRegs data r) s.locals = sptree.lookup r s.locals := by
  exact canonicalRegs_correct data r s
/- HOL4: ∀data s a. data_inv data s ⇒ inst (Arith (canonicalArith data a)) s = inst (Arith a) s -/
theorem canonicalArith_correct {α C F : Type} (data : knowledge) (s : wordSem.state α C F) (a : arith) : data_inv data s → inst (.Arith (canonicalArith data a)) s = inst (.Arith a) s := by
  intro h
  have hreg : ∀ r, get_var (canonicalRegs data r) s = get_var r s :=
    fun r => canonicalRegs_correct data r s h
  have hreg' : ∀ avoid r, get_var (canonicalRegs' avoid data r) s = get_var r s :=
    fun avoid r => canonicalRegs'_correct avoid data r s h
  cases a with
  | Binop op r1 r2 ri =>
      cases ri <;> simp [canonicalArith, canonicalImmReg', wordSem.inst, assign, word_exp, hreg, hreg']
  | Shift sh r1 r2 ri =>
      cases ri <;> simp [canonicalArith, canonicalImmReg', wordSem.inst, assign, word_exp, hreg, hreg']
  | Div r1 r2 r3 => simp [canonicalArith, wordSem.inst, assign, word_exp, get_vars, hreg]
  | LongMul r1 r2 r3 r4 => simp [canonicalArith, wordSem.inst, assign, word_exp, get_vars, hreg]
  | LongDiv r1 r2 r3 r4 r5 => simp [canonicalArith, wordSem.inst, assign, word_exp, get_vars, hreg]
  | AddCarry r1 r2 r3 r4 => simp [canonicalArith, wordSem.inst, assign, word_exp, get_vars, hreg, hreg']
  | AddOverflow r1 r2 r3 r4 => simp [canonicalArith, wordSem.inst, assign, word_exp, get_vars, hreg, hreg']
  | SubOverflow r1 r2 r3 r4 => simp [canonicalArith, wordSem.inst, assign, word_exp, get_vars, hreg, hreg']
  | IMul r1 r2 r3 r4 => simp [canonicalArith, wordSem.inst, assign, word_exp, get_vars, hreg, hreg']
  | IDiv r1 r2 r3 r4 => simp [canonicalArith, wordSem.inst, assign, word_exp, get_vars, hreg, hreg']
/- HOL4: ∀i1 i2. intToNum i1 = intToNum i2 ⇔ i1 = i2 -/
theorem intToNum_unique (i1 i2 : Int) : intToNum i1 = intToNum i2 ↔ i1 = i2 := by
  by_cases h1 : i1 < 0 <;> by_cases h2 : i2 < 0
  · simp [intToNum,h1,h2]
    constructor
    · intro h
      have hn : i1.natAbs = i2.natAbs := by omega
      have hi1 : (i1.natAbs : Int) = -i1 := by omega
      have hi2 : (i2.natAbs : Int) = -i2 := by omega
      omega
    · intro h; subst i2; rfl
  · simp [intToNum,h1,h2]
    constructor
    · intro h
      have hn1 : (i1.natAbs : Int) = -i1 := by omega
      have hn2 : (i2.natAbs : Int) = i2 := by omega
      have hp : 0 < i1.natAbs := by omega
      omega
    · intro h; omega
  · simp [intToNum,h1,h2]
    constructor
    · intro h
      have hn1 : (i1.natAbs : Int) = i1 := by omega
      have hn2 : (i2.natAbs : Int) = -i2 := by omega
      have hp : 0 < i2.natAbs := by omega
      omega
    · intro h; omega
  · simp [intToNum,h1,h2]
    constructor
    · intro h
      have hn1 : (i1.natAbs : Int) = i1 := by omega
      have hn2 : (i2.natAbs : Int) = i2 := by omega
      omega
    · intro h; subst i2; rfl
/- HOL4: ∀op1 op2. arithOpToNum op1 = arithOpToNum op2 ⇔ op1 = op2 -/
theorem arithOpToNum_eq (op1 op2 : asm.binop) : arithOpToNum op1 = arithOpToNum op2 ↔ op1 = op2 := by
  cases op1 <;> cases op2 <;> simp [arithOpToNum]
/- HOL4: ∀op1 op2. memOpToNum op1 = memOpToNum op2 ⇔ op1 = op2 -/
theorem memOpToNum_eq (op1 op2 : memop) : memOpToNum op1 = memOpToNum op2 ↔ op1 = op2 := by
  cases op1 <;> cases op2 <;> simp [memOpToNum]
/- HOL4: ∀data a. firstRegOfArith (canonicalArith data a) = firstRegOfArith a -/
theorem firstRegOfArith_canonicalArith (data : knowledge) (a : arith) : firstRegOfArith (canonicalArith data a) = firstRegOfArith a := by
  cases a <;> simp [canonicalArith, firstRegOfArith]
/- HOL4: ∀s. s with locals := s.locals = s -/
theorem data_inv_locals {α C F : Type} (s : wordSem.state α C F) : {s with locals := s.locals} = s := by
  cases s
  rfl
/- HOL4: ∀n1 n2 v1 v2 l. insert n1 v1 l = insert n1 v2 l ⇔ v1 = v2 -/
theorem insert_eq {α : Type} (n1 n2 : Nat) (v1 v2 : α) (l : HOL.num_map α) : sptree.insert n1 v1 l = sptree.insert n1 v2 l ↔ v1 = v2 := by
  constructor
  · intro h
    have h' := congrArg (fun t => sptree.lookup n1 t) h
    simpa [Aux.lookup_insert_same] using h'
  · intro h
    cases h
    rfl
/- HOL4: ∀op r0 a ofs w s r. ¬is_store op ∧ evaluate (Inst (Mem op r0 (Addr a ofs)),s) = (NONE,set_var r0 w s) ⇒ evaluate (Inst (Mem op r (Addr a ofs)),s) = (NONE,set_var r w s) -/
theorem evaluate_load_any_dest {α C F : Type} (op : memop) (r0 a r : Nat) (ofs : Int) (w : word_loc α) (s : wordSem.state α C F) :
  ¬ is_store op ∧ evaluate (.Inst (.Mem op r0 (.Addr a ofs)),s) = (none,set_var r0 w s) → evaluate (.Inst (.Mem op r (.Addr a ofs)),s) = (none,set_var r w s) := by
  intro h
  rcases h with ⟨hs,hv⟩
  cases op with
  | Store => simp [is_store] at hs
  | Store8 => simp [is_store] at hs
  | Store16 => simp [is_store] at hs
  | Store32 => simp [is_store] at hs
  | Load =>
    unfold evaluate at hv ⊢
    simp only [wordSem.inst] at hv ⊢
    generalize ha : word_exp s (.Op .Add [.Var a, .Const ofs]) = e at hv ⊢
    cases e with
    | none => simp at hv
    | some val =>
      cases val with
      | Loc x y => simp at hv
      | Word ad =>
        simp only [Option.map] at hv ⊢
        generalize hm : mem_load ad s = m at hv ⊢
        cases m with
        | none => simp at hv
        | some x =>
          simp only [Option.map] at hv ⊢
          have heq : set_var r0 x s = set_var r0 w s := by simpa using congrArg Prod.snd hv
          have hx : x = w := (insert_eq r0 r0 x w s.locals).1 (by simpa [set_var] using congrArg (fun t => t.locals) heq)
          subst x
          rfl
  | Load8 =>
    unfold evaluate at hv ⊢
    simp only [wordSem.inst] at hv ⊢
    generalize ha : word_exp s (.Op .Add [.Var a, .Const ofs]) = e at hv ⊢
    cases e with
    | none => simp at hv
    | some val =>
      cases val with
      | Loc x y => simp at hv
      | Word ad =>
        simp only [Option.map] at hv ⊢
        generalize hm : mem_load_byte_aux s.memory s.mdomain s.be ad = m at hv ⊢
        cases m with
        | none => simp at hv
        | some x =>
          simp only [Option.map] at hv ⊢
          have heq : set_var r0 (.Word (HOL.w2w x)) s = set_var r0 w s := by simpa using congrArg Prod.snd hv
          have hx : .Word (HOL.w2w x) = w := (insert_eq r0 r0 (.Word (HOL.w2w x)) w s.locals).1 (by simpa [set_var] using congrArg (fun t => t.locals) heq)
          rw [← hx]
  | Load16 =>
    simp [wordSem.evaluate, wordSem.inst] at hv ⊢
  | Load32 =>
    unfold evaluate at hv ⊢
    simp only [wordSem.inst] at hv ⊢
    generalize ha : word_exp s (.Op .Add [.Var a, .Const ofs]) = e at hv ⊢
    cases e with
    | none => simp at hv
    | some val =>
      cases val with
      | Loc x y => simp at hv
      | Word ad =>
        simp only [Option.map] at hv ⊢
        generalize hm : mem_load_32 s.memory s.mdomain s.be ad = m at hv ⊢
        cases m with
        | none => simp at hv
        | some x =>
          simp only [Option.map] at hv ⊢
          have heq : set_var r0 (.Word (HOL.w2w x)) s = set_var r0 w s := by simpa using congrArg Prod.snd hv
          have hx : .Word (HOL.w2w x) = w := (insert_eq r0 r0 (.Word (HOL.w2w x)) w s.locals).1 (by simpa [set_var] using congrArg (fun t => t.locals) heq)
          rw [← hx]
/- HOL4: ∀op r a ofs n u w s. ¬is_store op ∧ a ≠ n ⇒ (...) -/
theorem evaluate_load_set_var {α C F : Type} (op : memop) (r a n : Nat) (ofs : Int) (u w : word_loc α) (s : wordSem.state α C F) :
  ¬ is_store op ∧ a ≠ n → (evaluate (.Inst (.Mem op r (.Addr a ofs)), {s with locals := sptree.insert n u s.locals}) = (none,set_var r w {s with locals := sptree.insert n u s.locals}) ↔ evaluate (.Inst (.Mem op r (.Addr a ofs)),s) = (none,set_var r w s)) := by
  rintro ⟨hs, han⟩
  have hget : get_var a {s with locals := sptree.insert n u s.locals} = get_var a s := by
    simp [get_var, Aux.lookup_insert, han]
  have ha : word_exp {s with locals := sptree.insert n u s.locals} (.Op .Add [.Var a, .Const ofs]) =
      word_exp s (.Op .Add [.Var a, .Const ofs]) := by
    simp [word_exp, hget]
  have load_ext {op : memop} {r a : Nat} {ofs : Int} {w : word_loc α}
      {s t : wordSem.state α C F} (hs : ¬ is_store op)
      (hm : t.memory = s.memory) (hd : t.mdomain = s.mdomain) (hb : t.be = s.be)
      (ha : word_exp t (.Op .Add [.Var a, .Const ofs]) = word_exp s (.Op .Add [.Var a, .Const ofs])) :
      (evaluate (.Inst (.Mem op r (.Addr a ofs)), t) = (none,set_var r w t) ↔
       evaluate (.Inst (.Mem op r (.Addr a ofs)),s) = (none,set_var r w s)) := by
    cases op with
    | Store | Store8 | Store16 | Store32 => simp [is_store] at hs
    | Load =>
      unfold evaluate at *; simp only [wordSem.inst]; rw [ha]
      generalize he : word_exp s (.Op .Add [.Var a, .Const ofs]) = e
      cases e with
      | none => simp
      | some val =>
        cases val with
        | Loc x y => simp
        | Word ad =>
          have hload : mem_load ad t = mem_load ad s := by simp [mem_load, hm, hd]
          simp only [Option.map]; rw [hload]
          generalize hx : mem_load ad s = m
          cases m with
          | none => simp [hx]
          | some x =>
            simp [hx]
            constructor <;> intro h
            · have hs' : set_var r x t = set_var r w t := by exact h
              have ex : x = w := (insert_eq r r x w t.locals).1
                (by simpa [set_var] using congrArg (fun z => z.locals) hs')
              subst x; rfl
            · have hs' : set_var r x s = set_var r w s := by exact h
              have ex : x = w := (insert_eq r r x w s.locals).1
                (by simpa [set_var] using congrArg (fun z => z.locals) hs')
              subst x; rfl
    | Load8 =>
      unfold evaluate at *; simp only [wordSem.inst]; rw [ha]
      generalize he : word_exp s (.Op .Add [.Var a, .Const ofs]) = e
      cases e with
      | none => simp
      | some val =>
        cases val with
        | Loc x y => simp
        | Word ad =>
          have hload : mem_load_byte_aux t.memory t.mdomain t.be ad =
              mem_load_byte_aux s.memory s.mdomain s.be ad := by simp [hm, hd, hb]
          simp only [Option.map]; rw [hload]
          generalize hx : mem_load_byte_aux s.memory s.mdomain s.be ad = m
          cases m with
          | none => simp [hx]
          | some x =>
            simp [hx]
            constructor <;> intro h
            · have hs' : set_var r (.Word (HOL.w2w x)) t = set_var r w t := by exact h
              have ex : .Word (HOL.w2w x) = w := (insert_eq r r (.Word (HOL.w2w x)) w t.locals).1
                (by simpa [set_var] using congrArg (fun z => z.locals) hs')
              rw [← ex]
            · have hs' : set_var r (.Word (HOL.w2w x)) s = set_var r w s := by exact h
              have ex : .Word (HOL.w2w x) = w := (insert_eq r r (.Word (HOL.w2w x)) w s.locals).1
                (by simpa [set_var] using congrArg (fun z => z.locals) hs')
              rw [← ex]
    | Load16 => simp [wordSem.evaluate, wordSem.inst] at hs ⊢
    | Load32 =>
      unfold evaluate at *; simp only [wordSem.inst]; rw [ha]
      generalize he : word_exp s (.Op .Add [.Var a, .Const ofs]) = e
      cases e with
      | none => simp
      | some val =>
        cases val with
        | Loc x y => simp
        | Word ad =>
          have hload : mem_load_32 t.memory t.mdomain t.be ad =
              mem_load_32 s.memory s.mdomain s.be ad := by simp [hm, hd, hb]
          simp only [Option.map]; rw [hload]
          generalize hx : mem_load_32 s.memory s.mdomain s.be ad = m
          cases m with
          | none => simp [hx]
          | some x =>
            simp [hx]
            constructor <;> intro h
            · have hs' : set_var r (.Word (HOL.w2w x)) t = set_var r w t := by exact h
              have ex : .Word (HOL.w2w x) = w := (insert_eq r r (.Word (HOL.w2w x)) w t.locals).1
                (by simpa [set_var] using congrArg (fun z => z.locals) hs')
              rw [← ex]
            · have hs' : set_var r (.Word (HOL.w2w x)) s = set_var r w s := by exact h
              have ex : .Word (HOL.w2w x) = w := (insert_eq r r (.Word (HOL.w2w x)) w s.locals).1
                (by simpa [set_var] using congrArg (fun z => z.locals) hs')
              rw [← ex]
  exact load_ext hs rfl rfl rfl ha
/- HOL4: ∀op r a a' ofs w s. ¬is_store op ∧ lookup a' s.locals = lookup a s.locals ∧ evaluate (...) = (...) ⇒ ... -/
theorem evaluate_load_change_addr {α C F : Type} (op : memop) (r a a' : Nat) (ofs : Int) (w : word_loc α) (s : wordSem.state α C F) :
  ¬is_store op ∧ sptree.lookup a' s.locals = sptree.lookup a s.locals ∧ evaluate (.Inst (.Mem op r (.Addr a ofs)),s) = (none,set_var r w s) → evaluate (.Inst (.Mem op r (.Addr a' ofs)),s) = (none,set_var r w s) := by
  rintro ⟨hs, ha, hv⟩
  cases op with
  | Load | Load8 | Load32 =>
    simpa [wordSem.evaluate, wordSem.inst, wordSem.word_exp, wordSem.get_var, ha] using hv
  | Load16 => simp [wordSem.evaluate, wordSem.inst] at hv
  | Store | Store8 | Store16 | Store32 => simp [is_store] at hs
/- HOL4: ∀a w s1 s2. evaluate (Inst (Arith a),s1) = (NONE,set_var (firstRegOfArith a) w s1) ∧ can_mem_arith a ∧ s2.locals = s1.locals ⇒ evaluate (Inst (Arith a),s2) = (NONE,set_var (firstRegOfArith a) w s2) -/
theorem evaluate_arith_agree {α C F : Type} (a : arith) (w : word_loc α) (s1 s2 : wordSem.state α C F) :
  evaluate (.Inst (.Arith a), s1) = (none, set_var (firstRegOfArith a) w s1) ∧ can_mem_arith a ∧ s2.locals = s1.locals →
    evaluate (.Inst (.Arith a), s2) = (none, set_var (firstRegOfArith a) w s2) := by
  rintro ⟨hv, hc, hl⟩
  have hget : ∀ r, get_var r s2 = get_var r s1 := by
    intro r
    simp [get_var, hl]
  cases a with
  | Binop op r1 r2 ri =>
      cases ri with
      | Reg r3 =>
          have he : word_exp s2 (.Op op [.Var r2, .Var r3]) =
              word_exp s1 (.Op op [.Var r2, .Var r3]) := by simp [word_exp, hget]
          unfold evaluate at hv ⊢
          simp [wordSem.inst, assign] at hv ⊢
          rw [he]
          generalize hx : word_exp s1 (.Op op [.Var r2, .Var r3]) = e at hv ⊢
          cases e with
          | none => simp at hv
          | some x =>
              simp only [Option.map] at hv ⊢
              have hs : set_var r1 x s1 = set_var r1 w s1 := by simpa using congrArg Prod.snd hv
              have hxw : x = w := (insert_eq r1 r1 x w s1.locals).1
                (by simpa [set_var] using congrArg (fun z => z.locals) hs)
              subst x
              rfl
      | Imm i =>
          have he : word_exp s2 (.Op op [.Var r2, .Const i]) =
              word_exp s1 (.Op op [.Var r2, .Const i]) := by simp [word_exp, hget]
          unfold evaluate at hv ⊢
          simp [wordSem.inst, assign] at hv ⊢
          rw [he]
          generalize hx : word_exp s1 (.Op op [.Var r2, .Const i]) = e at hv ⊢
          cases e with
          | none => simp at hv
          | some x =>
              simp only [Option.map] at hv ⊢
              have hs : set_var r1 x s1 = set_var r1 w s1 := by simpa using congrArg Prod.snd hv
              have hxw : x = w := (insert_eq r1 r1 x w s1.locals).1
                (by simpa [set_var] using congrArg (fun z => z.locals) hs)
              subst x
              rfl
  | Shift sh r1 r2 ri =>
      cases ri with
      | Imm i =>
          have he : word_exp s2 (.Shift sh (.Var r2) (.Const i)) =
              word_exp s1 (.Shift sh (.Var r2) (.Const i)) := by simp [word_exp, hget]
          unfold evaluate at hv ⊢
          simp [wordSem.inst, assign] at hv ⊢
          rw [he]
          generalize hx : word_exp s1 (.Shift sh (.Var r2) (.Const i)) = e at hv ⊢
          cases e with
          | none => simp at hv
          | some x =>
              simp only [Option.map] at hv ⊢
              have hs : set_var r1 x s1 = set_var r1 w s1 := by simpa using congrArg Prod.snd hv
              have hxw : x = w := (insert_eq r1 r1 x w s1.locals).1
                (by simpa [set_var] using congrArg (fun z => z.locals) hs)
              subst x
              rfl
      | Reg r3 => simp_all [can_mem_arith]
  | Div r1 r2 r3 =>
      have he : get_vars [r3,r2] s2 = get_vars [r3,r2] s1 := by simp [get_vars, hget]
      unfold evaluate at hv ⊢
      simp [wordSem.inst] at hv ⊢
      rw [he]
      generalize hx : get_vars [r3,r2] s1 = e at hv ⊢
      cases e with
      | none => simp at hv
      | some xs =>
          cases xs with
          | nil => simp at hv
          | cons x xs =>
              cases xs with
              | nil => simp at hv
              | cons y ys =>
                  cases ys with
                  | nil =>
                      cases x with
                      | Word x =>
                          cases y with
                          | Word y =>
                              by_cases hzero : x = HOL.n2w 0
                              · simp [hzero] at hv
                              · simp [hzero, firstRegOfArith] at hv ⊢
                                have hs : set_var r1 (.Word (BitVec.sdiv y x)) s1 = set_var r1 w s1 := by
                                  simpa using hv
                                have hxw : .Word (BitVec.sdiv y x) = w :=
                                  (insert_eq r1 r1 (.Word (BitVec.sdiv y x)) w s1.locals).1
                                    (by simpa [set_var] using congrArg (fun z => z.locals) hs)
                                rw [← hxw]
                          | Loc a b => simp at hv
                      | Loc a b => simp at hv
                  | cons z zs => simp at hv
  | LongMul r1 r2 r3 r4 => simp [can_mem_arith] at hc
  | LongDiv r1 r2 r3 r4 r5 => simp [can_mem_arith] at hc
  | AddCarry r1 r2 r3 r4 => simp [can_mem_arith] at hc
  | AddOverflow r1 r2 r3 r4 => simp [can_mem_arith] at hc
  | SubOverflow r1 r2 r3 r4 => simp [can_mem_arith] at hc
  | IMul r1 r2 r3 r4 => simp [can_mem_arith] at hc
  | IDiv r1 r2 r3 r4 => simp [can_mem_arith] at hc
/- HOL4: ∀a w s m. can_mem_arith a ⇒ (...) -/
theorem evaluate_arith_memory {α C F : Type} (a : arith) (w : word_loc α) (s : wordSem.state α C F) (m : HOL.word α → word_loc α) :
  can_mem_arith a → (evaluate (.Inst (.Arith a), {s with memory := m}) = (none,set_var (firstRegOfArith a) w {s with memory := m}) ↔ evaluate (.Inst (.Arith a),s) = (none,set_var (firstRegOfArith a) w s)) := by
  intro hc
  constructor
  · intro h
    exact evaluate_arith_agree a w {s with memory := m} s ⟨h, hc, rfl⟩
  · intro h
    exact evaluate_arith_agree a w s {s with memory := m} ⟨h, hc, rfl⟩
/- HOL4: ∀data n. wf_data data ∧ lookup n data.to_canonical = NONE ⇒ ... -/
theorem wf_data_untracked {data : knowledge} (n : Nat) : wf_data data ∧ sptree.lookup n data.to_canonical = none →
  (∀ r v, sptree.lookup r data.to_canonical = some v → r ≠ n ∧ v ≠ n) ∧
  (∀ r v, sptree.lookup r data.to_latest = some v → r ≠ n ∧ v ≠ n) ∧
  (∀ k v, balanced_map.lookup listCmp k data.instrs_mem = some v → v ≠ n) ∧
  (∀ a v, balanced_map.lookup listCmp (instToNumList (.Arith a)) data.instrs_mem = some v →
    ¬ n ∈ arithReads a ∧ can_mem_arith a) ∧
  (∀ op src v, balanced_map.lookup listCmp (OpCurrHeapToNumList op src) data.instrs_mem = some v → src ≠ n) ∧
  (∀ x v, HOL.ALOOKUP data.gets_mem x = some v → v ≠ n) ∧
  (∀ k v, balanced_map.lookup listCmp k data.loads_mem = some v → v ≠ n) ∧
  (∀ op a ofs v, balanced_map.lookup listCmp (loadToNumList op a ofs) data.loads_mem = some v → a ≠ n) := by
  rintro ⟨hw, hn⟩
  rcases hw with ⟨hcan, hlat, hinstr, harith, hheap, hgets, hdist, hiinv, hloads, hloadkey, hlinv⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r v hr
    have hv := (hcan r v hr).1
    constructor
    · intro e; subst r; simp [hn] at hr
    · intro e; subst v; simp [hn] at hv
  · intro r v hr
    have dr := (hlat r v hr).1
    have dv := (hlat r v hr).2
    constructor
    · intro e; subst r; exact (by simpa [Aux.domain_iff, hn] using dr)
    · intro e; subst v; exact (by simpa [Aux.domain_iff, hn] using dv)
  · intro k v hk
    have hv := (hinstr k v hk)
    intro e; subst v; simp [hn] at hv
  · intro a v hk
    have ha := harith a v hk
    refine ⟨?_, ha.2⟩
    intro hm
    have every_mem : ∀ (xs : List Nat), HOL.EVERY (fun r => sptree.lookup r data.to_canonical = some r) xs →
        ∀ x, x ∈ xs → sptree.lookup x data.to_canonical = some x := by
      intro xs hx
      induction xs with
      | nil => simp
      | cons y ys ih =>
          simp [HOL.EVERY] at hx
          intro x hxm
          rcases List.mem_cons.mp hxm with rfl | hxm
          · exact hx.1
          · exact ih hx.2 x hxm
    have hsome := every_mem (arithReads a) ha.1 n hm
    rw [hn] at hsome
    cases hsome
  · intro op src v hk
    have hs := hheap op src v hk
    intro e; subst src; simp [hn] at hs
  · intro x v hk
    have hv := hgets x v hk
    intro e; subst v; simp [hn] at hv
  · intro k v hk
    have hv := hloads k v hk
    intro e; subst v; simp [hn] at hv
  · intro op a ofs v hk
    have ha := hloadkey op a ofs v hk
    intro e; subst a; simp [hn] at ha
/- HOL4: ∀data s n v. lookup n data.to_canonical = NONE ⇒ data_inv data (set_var n v s) = data_inv data s -/
theorem data_inv_set_var {α C F : Type} (data : knowledge) (s : wordSem.state α C F) (n : Nat) (v : word_loc α) :
  sptree.lookup n data.to_canonical = none → (data_inv data (set_var n v s) ↔ data_inv data s) := by
  intro hn
  constructor
  · rintro ⟨hw, hi⟩
    exact ⟨hw, Aux.M13PartE.semAgree n hw hn (fun x hx => (Aux.M13PartE.getSet n x v s hx).symm) rfl
      (fun op r a ofs w ho ha he => (evaluate_load_set_var op r a n ofs v w s ⟨ho, ha⟩).mp he) hi⟩
  · rintro ⟨hw, hi⟩
    exact ⟨hw, Aux.M13PartE.semAgree n hw hn (fun x hx => Aux.M13PartE.getSet n x v s hx) rfl
      (fun op r a ofs w ho ha he => (evaluate_load_set_var op r a n ofs v w s ⟨ho, ha⟩).mpr he) hi⟩
/- HOL4: ∀a r w s. can_mem_arith a ∧ ¬MEM r (arithReads a) ⇒ (...) -/
theorem evaluate_arith_unset_var {α C F : Type} (a : arith) (r : Nat) (w : word_loc α) (s : wordSem.state α C F) : can_mem_arith a ∧ ¬ r ∈ arithReads a → (evaluate (.Inst (.Arith a), unset_var r s) = (none,set_var (firstRegOfArith a) w (unset_var r s)) ↔ evaluate (.Inst (.Arith a),s) = (none,set_var (firstRegOfArith a) w s)) := by
  rintro ⟨hc, hr⟩
  exact Aux.M13PartE.arithReadsAgree a s (unset_var r s) w hc
    fun x hx => Aux.M13PartE.getUnset r x s fun e => hr (e ▸ hx)

/- HOL4: ∀s. data_inv empty_data s -/
theorem data_inv_empty {α C F : Type} (s : wordSem.state α C F) : data_inv empty_data s := by
  have hw : wf_data empty_data := by
    simp [wf_data, empty_data, Aux.lookup_LN, balanced_map.empty,
      balanced_map.lookup, balanced_map.invariant, HOL.ALOOKUP, HOL.ALL_DISTINCT]
  refine ⟨hw, ?_⟩
  simp [sem_inv, empty_data, Aux.lookup_LN, balanced_map.empty, balanced_map.lookup, HOL.ALOOKUP]
/- HOL4: ∀x y. listCmp x y = Greater ⇔ listCmp y x = Less -/
theorem antisym_listCmp (x y : List Nat) : listCmp x y = .GREATER ↔ listCmp y x = .LESS := by
  induction x generalizing y with
  | nil => cases y <;> simp [listCmp]
  | cons a xs ih =>
      cases y with
      | nil => simp [listCmp]
      | cons b ys =>
          by_cases h : a = b
          · subst b
            simpa [listCmp] using ih ys
          · simp only [listCmp, if_neg h]
            have h' : ¬ b = a := Ne.symm h
            by_cases hab : a > b
            · have hba : ¬ b > a := by omega
              simp [hab, hba, h']
            · have hba : b > a := by omega
              simp [hab, hba, h']
/- HOL4: ∀x y z. listCmp x y = Less ∧ listCmp y z = Less ⇒ listCmp x z = Less -/
theorem transit_listCmp (x y z : List Nat) : listCmp x y = .LESS ∧ listCmp y z = .LESS → listCmp x z = .LESS := by
  induction x generalizing y z with
  | nil => cases y <;> cases z <;> simp [listCmp]
  | cons a xs ih =>
    cases y with
    | nil => simp [listCmp]
    | cons b ys =>
      cases z with
      | nil => simp [listCmp]
      | cons c zs =>
        intro h
        rcases h with ⟨hxy, hyz⟩
        by_cases hab : a = b
        · by_cases hbc : b = c
          · subst b; subst c
            simp [listCmp] at hxy hyz ⊢
            exact ih ys zs ⟨hxy,hyz⟩
          · have hbc' : b < c ∨ c < b := by omega
            rcases hbc' with hbc'|hbc'
            · simp [listCmp, hab, hbc, hbc'] at hxy hyz ⊢ <;> omega
            · simp [listCmp, hab, hbc, hbc'] at hxy hyz ⊢ <;> omega
        · by_cases hbc : b = c
          · subst c
            have hab' : a < b ∨ b < a := by omega
            rcases hab' with hab'|hab'
            · simp [listCmp, hab, hab'] at hxy hyz ⊢ <;> omega
            · simp [listCmp, hab, hab'] at hxy hyz ⊢ <;> omega
          · have hab' : a < b := by
              have := hxy
              simp [listCmp, hab] at this
              exact by omega
            have hbc' : b < c := by
              have := hyz
              simp [listCmp, hbc] at this
              exact by omega
            by_cases hac : a = c
            · exfalso; omega
            · by_cases hca : c < a
              · exfalso; omega
              · simp [listCmp, hac, hca]
/- HOL4: TotOrd listCmp -/
theorem TotOrd_listCmp : HOL.TotOrd listCmp := by
  have heq : ∀ x y : List Nat, listCmp x y = .EQUAL ↔ x = y := by
    intro x y
    induction x generalizing y with
    | nil => cases y <;> simp [listCmp]
    | cons a xs ih =>
        cases y with
        | nil => simp [listCmp]
        | cons b ys =>
            by_cases h : a = b
            · subst b
              simpa [listCmp] using ih ys
            · have h' : ¬ b = a := Ne.symm h
              by_cases hba : b < a <;> simp [listCmp, h, h', hba]
  refine ⟨heq, antisym_listCmp, ?_⟩
  intro x y z hxy hyz
  exact transit_listCmp x y z ⟨hxy, hyz⟩
/- HOL4: ∀s1 s2. shiftToNum s1 = shiftToNum s2 ⇔ s1 = s2 -/
theorem shiftToNum_eq (s1 s2 : shift) : shiftToNum s1 = shiftToNum s2 ↔ s1 = s2 := by
  cases s1 <;> cases s2 <;> simp [shiftToNum]
/- HOL4: ∀data. wf_data data ⇒ wf_data (data with loads_mem := empty) -/
theorem wf_data_loads_wipe (data : knowledge) : wf_data data → wf_data {data with loads_mem := balanced_map.empty} := by
  intro h
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩
  refine ⟨h1,h2,h3,h4,h5,h6,h7,h8,?_,?_,?_⟩
  · intro k v hv; simp [balanced_map.empty, balanced_map.lookup] at hv
  · intro op a ofs v hv; simp [balanced_map.empty, balanced_map.lookup] at hv
  · simp [balanced_map.empty, balanced_map.invariant]
/- HOL4: wf_data empty_data -/
theorem wf_data_empty : wf_data empty_data := by
  simp [wf_data, empty_data, Aux.lookup_LN, balanced_map.empty, balanced_map.lookup, balanced_map.invariant,
    HOL.ALOOKUP, HOL.ALL_DISTINCT]
/- HOL4: ∀p data data' q. pre_alloc_conventions p ∧ word_cse data p = (data',q) ⇒ pre_alloc_conventions q -/
theorem word_cse_pre_alloc_conventions (p : wordLang.prog) (data data' : knowledge) (q : wordLang.prog) : pre_alloc_conventions p ∧ word_cse data p = (data',q) → pre_alloc_conventions q := by
  rintro ⟨hp, he⟩
  exact Aux.M13PartE.leafyRun Aux.M13PartE.leafyPre hp he
/- HOL4: ∀p data data' q. wf_data data ∧ word_cse data p = (data',q) ⇒ wf_data data' -/
theorem word_cse_wf_data (p : wordLang.prog) (data data' : knowledge) (q : wordLang.prog) : wf_data data ∧ word_cse data p = (data',q) → wf_data data' := by
  rintro ⟨hw, he⟩
  have h : Aux.M13PartE.Wf (word_cse data p).1 := Aux.M13PartE.wfCse p data hw
  rw [he] at h
  exact h
/- HOL4: ∀p data c data' q. full_inst_ok_less c p ∧ word_cse data p = (data',q) ⇒ full_inst_ok_less c q -/
theorem word_cse_full_inst_ok_less (p : wordLang.prog) (data data' : knowledge) (c : asm.asm_config) (q : wordLang.prog) : full_inst_ok_less c p ∧ word_cse data p = (data',q) → full_inst_ok_less c q := by
  rintro ⟨hp, he⟩
  exact Aux.M13PartE.leafyRun (Aux.M13PartE.leafyFull c) hp he
/- HOL4: ∀p data data' q. every_inst two_reg_inst p ∧ word_cse data p = (data',q) ⇒ every_inst two_reg_inst q -/
theorem word_cse_every_inst_two_reg (p : wordLang.prog) (data data' : knowledge) (q : wordLang.prog) : every_inst two_reg_inst p ∧ word_cse data p = (data',q) → every_inst two_reg_inst q := by
  rintro ⟨hp, he⟩
  exact Aux.M13PartE.leafyRun (Aux.M13PartE.leafyEvery two_reg_inst) hp he
/- HOL4: ∀p data data' q. every_inst distinct_tar_reg p ∧ word_cse data p = (data',q) ⇒ every_inst distinct_tar_reg q -/
theorem word_cse_every_inst_distinct_tar_reg (p : wordLang.prog) (data data' : knowledge) (q : wordLang.prog) : every_inst distinct_tar_reg p ∧ word_cse data p = (data',q) → every_inst distinct_tar_reg q := by
  rintro ⟨hp, he⟩
  exact Aux.M13PartE.leafyRun (Aux.M13PartE.leafyEvery distinct_tar_reg) hp he

/- HOL4: ∀a r u w s. can_mem_arith a ∧ ¬MEM r (arithReads a) ⇒ (evaluate (Inst (Arith a),set_var r u s) = (NONE,set_var (firstRegOfArith a) w (set_var r u s)) ⇔ evaluate (Inst (Arith a),s) = (NONE,set_var (firstRegOfArith a) w s)) -/
theorem evaluate_arith_set_var {α C F : Type} (a : arith) (r : Nat) (u w : word_loc α) (s : wordSem.state α C F) :
  can_mem_arith a ∧ ¬ r ∈ arithReads a →
    (evaluate (.Inst (.Arith a), set_var r u s) = (none, set_var (firstRegOfArith a) w (set_var r u s)) ↔
     evaluate (.Inst (.Arith a), s) = (none, set_var (firstRegOfArith a) w s)) := by
  rintro ⟨hc, hr⟩
  have hget : ∀ x, x ∈ arithReads a → get_var x (set_var r u s) = get_var x s := by
    intro x hx
    have hne : x ≠ r := by intro he; subst x; exact hr hx
    simp [set_var, get_var, Aux.lookup_insert, hne]
  cases a with
  | Binop op r1 r2 ri =>
      cases ri with
      | Reg r3 =>
          simp [arithReads] at hr
          have he : word_exp (set_var r u s) (.Op op [.Var r2, .Var r3]) =
              word_exp s (.Op op [.Var r2, .Var r3]) := by
            simp [word_exp, hget r2 (by simp [arithReads]), hget r3 (by simp [arithReads])]
          unfold evaluate at *
          simp [wordSem.inst, assign] at *
          rw [he]
          generalize hx : word_exp s (.Op op [.Var r2, .Var r3]) = e
          cases e with
          | none => simp
          | some x =>
              simp only [Option.map]
              constructor <;> intro hv
              · have hs : set_var r1 x (set_var r u s) = set_var r1 w (set_var r u s) := by simpa using hv
                have hxw : x = w := (insert_eq r1 r1 x w (set_var r u s).locals).1
                  (by simpa [set_var] using congrArg (fun z => z.locals) hs)
                subst x; rfl
              · have hs : set_var r1 x s = set_var r1 w s := by simpa using hv
                have hxw : x = w := (insert_eq r1 r1 x w s.locals).1
                  (by simpa [set_var] using congrArg (fun z => z.locals) hs)
                subst x; rfl
      | Imm i =>
          simp [arithReads] at hr
          have he : word_exp (set_var r u s) (.Op op [.Var r2, .Const i]) =
              word_exp s (.Op op [.Var r2, .Const i]) := by
            simp [word_exp, hget r2 (by simp [arithReads])]
          unfold evaluate at *
          simp [wordSem.inst, assign] at *
          rw [he]
          generalize hx : word_exp s (.Op op [.Var r2, .Const i]) = e
          cases e with
          | none => simp
          | some x =>
              simp only [Option.map]
              constructor <;> intro hv
              · have hs : set_var r1 x (set_var r u s) = set_var r1 w (set_var r u s) := by simpa using hv
                have hxw : x = w := (insert_eq r1 r1 x w (set_var r u s).locals).1
                  (by simpa [set_var] using congrArg (fun z => z.locals) hs)
                subst x; rfl
              · have hs : set_var r1 x s = set_var r1 w s := by simpa using hv
                have hxw : x = w := (insert_eq r1 r1 x w s.locals).1
                  (by simpa [set_var] using congrArg (fun z => z.locals) hs)
                subst x; rfl
  | Shift sh r1 r2 ri =>
      cases ri with
      | Imm i =>
          simp [arithReads] at hr
          have he : word_exp (set_var r u s) (.Shift sh (.Var r2) (.Const i)) =
              word_exp s (.Shift sh (.Var r2) (.Const i)) := by
            simp [word_exp, hget r2 (by simp [arithReads])]
          unfold evaluate at *
          simp [wordSem.inst, assign] at *
          rw [he]
          generalize hx : word_exp s (.Shift sh (.Var r2) (.Const i)) = e
          cases e with
          | none => simp
          | some x =>
              simp only [Option.map]
              constructor <;> intro hv
              · have hs : set_var r1 x (set_var r u s) = set_var r1 w (set_var r u s) := by simpa using hv
                have hxw : x = w := (insert_eq r1 r1 x w (set_var r u s).locals).1
                  (by simpa [set_var] using congrArg (fun z => z.locals) hs)
                subst x; rfl
              · have hs : set_var r1 x s = set_var r1 w s := by simpa using hv
                have hxw : x = w := (insert_eq r1 r1 x w s.locals).1
                  (by simpa [set_var] using congrArg (fun z => z.locals) hs)
                subst x; rfl
      | Reg r3 => simp [can_mem_arith] at hc
  | Div r1 r2 r3 =>
      simp [arithReads] at hr
      have he : get_vars [r3,r2] (set_var r u s) = get_vars [r3,r2] s := by
        simp [get_vars, hget r3 (by simp [arithReads]), hget r2 (by simp [arithReads])]
      unfold evaluate at *
      simp [wordSem.inst] at *
      rw [he]
      generalize hx : get_vars [r3,r2] s = e
      cases e with
      | none => simp
      | some xs =>
          cases xs with
          | nil => simp
          | cons x xs =>
              cases xs with
              | nil => simp
              | cons y ys =>
                  cases ys with
                  | nil =>
                      cases x with
                      | Word x =>
                          cases y with
                          | Word y =>
                              by_cases hzero : x = HOL.n2w 0
                              · simp [hzero]
                              · simp [hzero, firstRegOfArith]
                                constructor <;> intro hv
                                · have hs : set_var r1 (.Word (BitVec.sdiv y x)) (set_var r u s) =
                                      set_var r1 w (set_var r u s) := by simpa using hv
                                  have hxw : .Word (BitVec.sdiv y x) = w :=
                                    (insert_eq r1 r1 (.Word (BitVec.sdiv y x)) w (set_var r u s).locals).1
                                      (by simpa [set_var] using congrArg (fun z => z.locals) hs)
                                  rw [← hxw]
                                · have hs : set_var r1 (.Word (BitVec.sdiv y x)) s = set_var r1 w s := by simpa using hv
                                  have hxw : .Word (BitVec.sdiv y x) = w :=
                                    (insert_eq r1 r1 (.Word (BitVec.sdiv y x)) w s.locals).1
                                      (by simpa [set_var] using congrArg (fun z => z.locals) hs)
                                  rw [← hxw]
                          | Loc a b => simp
                      | Loc a b => simp
                  | cons z zs => simp
  | LongMul r1 r2 r3 r4 => simp [can_mem_arith] at hc
  | LongDiv r1 r2 r3 r4 r5 => simp [can_mem_arith] at hc
  | AddCarry r1 r2 r3 r4 => simp [can_mem_arith] at hc
  | AddOverflow r1 r2 r3 r4 => simp [can_mem_arith] at hc
  | SubOverflow r1 r2 r3 r4 => simp [can_mem_arith] at hc
  | IMul r1 r2 r3 r4 => simp [can_mem_arith] at hc
  | IDiv r1 r2 r3 r4 => simp [can_mem_arith] at hc
/- HOL4: ∀op r a ofs n w s. ¬is_store op ∧ a ≠ n ⇒ (evaluate (Inst (Mem op r (Addr a ofs)),unset_var n s) = (NONE,set_var r w (unset_var n s)) ⇔ evaluate (Inst (Mem op r (Addr a ofs)),s) = (NONE,set_var r w s)) -/
theorem evaluate_load_unset_var {α C F : Type} (op : memop) (r a n : Nat) (ofs : Int) (w : word_loc α) (s : wordSem.state α C F) :
  ¬ is_store op ∧ a ≠ n →
    (evaluate (.Inst (.Mem op r (.Addr a ofs)), unset_var n s) = (none, set_var r w (unset_var n s)) ↔
     evaluate (.Inst (.Mem op r (.Addr a ofs)), s) = (none, set_var r w s)) := by
  intro h
  rcases h with ⟨hs, han⟩
  have hget : get_var a (unset_var n s) = get_var a s := by
    simp [unset_var, get_var, Aux.lookup_delete, han]
  have ha : word_exp (unset_var n s) (.Op .Add [.Var a, .Const ofs]) =
      word_exp s (.Op .Add [.Var a, .Const ofs]) := by
    simp [word_exp, hget]
  have load_ext {op : memop} {r a : Nat} {ofs : Int} {w : word_loc α}
      {s t : wordSem.state α C F} (hs : ¬ is_store op)
      (hm : t.memory = s.memory) (hd : t.mdomain = s.mdomain) (hb : t.be = s.be)
      (ha : word_exp t (.Op .Add [.Var a, .Const ofs]) = word_exp s (.Op .Add [.Var a, .Const ofs])) :
      (evaluate (.Inst (.Mem op r (.Addr a ofs)), t) = (none,set_var r w t) ↔
       evaluate (.Inst (.Mem op r (.Addr a ofs)),s) = (none,set_var r w s)) := by
    cases op with
    | Store | Store8 | Store16 | Store32 => simp [is_store] at hs
    | Load =>
      unfold evaluate at *; simp only [wordSem.inst]; rw [ha]
      generalize he : word_exp s (.Op .Add [.Var a, .Const ofs]) = e
      cases e with
      | none => simp
      | some val =>
        cases val with
        | Loc x y => simp
        | Word ad =>
          have hload : mem_load ad t = mem_load ad s := by simp [mem_load, hm, hd]
          simp only [Option.map]; rw [hload]
          generalize hx : mem_load ad s = m
          cases m with
          | none => simp [hx]
          | some x =>
            simp [hx]
            constructor <;> intro h
            · have hs' : set_var r x t = set_var r w t := by exact h
              have ex : x = w := (insert_eq r r x w t.locals).1
                (by simpa [set_var] using congrArg (fun z => z.locals) hs')
              subst x; rfl
            · have hs' : set_var r x s = set_var r w s := by exact h
              have ex : x = w := (insert_eq r r x w s.locals).1
                (by simpa [set_var] using congrArg (fun z => z.locals) hs')
              subst x; rfl
    | Load8 =>
      unfold evaluate at *; simp only [wordSem.inst]; rw [ha]
      generalize he : word_exp s (.Op .Add [.Var a, .Const ofs]) = e
      cases e with
      | none => simp
      | some val =>
        cases val with
        | Loc x y => simp
        | Word ad =>
          have hload : mem_load_byte_aux t.memory t.mdomain t.be ad =
              mem_load_byte_aux s.memory s.mdomain s.be ad := by simp [hm, hd, hb]
          simp only [Option.map]; rw [hload]
          generalize hx : mem_load_byte_aux s.memory s.mdomain s.be ad = m
          cases m with
          | none => simp [hx]
          | some x =>
            simp [hx]
            constructor <;> intro h
            · have hs' : set_var r (.Word (HOL.w2w x)) t = set_var r w t := by exact h
              have ex : .Word (HOL.w2w x) = w := (insert_eq r r (.Word (HOL.w2w x)) w t.locals).1
                (by simpa [set_var] using congrArg (fun z => z.locals) hs')
              rw [← ex]
            · have hs' : set_var r (.Word (HOL.w2w x)) s = set_var r w s := by exact h
              have ex : .Word (HOL.w2w x) = w := (insert_eq r r (.Word (HOL.w2w x)) w s.locals).1
                (by simpa [set_var] using congrArg (fun z => z.locals) hs')
              rw [← ex]
    | Load16 => simp [wordSem.evaluate, wordSem.inst] at hs ⊢
    | Load32 =>
      unfold evaluate at *; simp only [wordSem.inst]; rw [ha]
      generalize he : word_exp s (.Op .Add [.Var a, .Const ofs]) = e
      cases e with
      | none => simp
      | some val =>
        cases val with
        | Loc x y => simp
        | Word ad =>
          have hload : mem_load_32 t.memory t.mdomain t.be ad =
              mem_load_32 s.memory s.mdomain s.be ad := by simp [hm, hd, hb]
          simp only [Option.map]; rw [hload]
          generalize hx : mem_load_32 s.memory s.mdomain s.be ad = m
          cases m with
          | none => simp [hx]
          | some x =>
            simp [hx]
            constructor <;> intro h
            · have hs' : set_var r (.Word (HOL.w2w x)) t = set_var r w t := by exact h
              have ex : .Word (HOL.w2w x) = w := (insert_eq r r (.Word (HOL.w2w x)) w t.locals).1
                (by simpa [set_var] using congrArg (fun z => z.locals) hs')
              rw [← ex]
            · have hs' : set_var r (.Word (HOL.w2w x)) s = set_var r w s := by exact h
              have ex : .Word (HOL.w2w x) = w := (insert_eq r r (.Word (HOL.w2w x)) w s.locals).1
                (by simpa [set_var] using congrArg (fun z => z.locals) hs')
              rw [← ex]
  exact load_ext hs rfl rfl rfl ha
/- HOL4: ∀data s n. lookup n data.to_canonical = NONE ⇒ data_inv data (unset_var n s) = data_inv data s -/
theorem data_inv_unset_var {α C F : Type} (data : knowledge) (s : wordSem.state α C F) (n : Nat) :
  sptree.lookup n data.to_canonical = none → (data_inv data (unset_var n s) ↔ data_inv data s) := by
  intro hn
  constructor
  · rintro ⟨hw, hi⟩
    exact ⟨hw, Aux.M13PartE.semAgree n hw hn (fun x hx => (Aux.M13PartE.getUnset n x s hx).symm) rfl
      (fun op r a ofs w ho ha he => (evaluate_load_unset_var op r a n ofs w s ⟨ho, ha⟩).mp he) hi⟩
  · rintro ⟨hw, hi⟩
    exact ⟨hw, Aux.M13PartE.semAgree n hw hn (fun x hx => Aux.M13PartE.getUnset n x s hx) rfl
      (fun op r a ofs w ho ha he => (evaluate_load_unset_var op r a n ofs w s ⟨ho, ha⟩).mpr he) hi⟩
/- HOL4: ∀data s l r v. lookup r data.to_canonical = NONE ⇒ data_inv data (s with locals := l) ⇒ data_inv data (s with locals := insert r v l) -/
theorem not_seen_data_inv_alist_insert {α C F : Type} (data : knowledge) (s : wordSem.state α C F)
    (l : HOL.num_map (word_loc α)) (r : Nat) (v : word_loc α) :
  sptree.lookup r data.to_canonical = none → data_inv data {s with locals := l} →
    data_inv data {s with locals := sptree.insert r v l} := by
  intro hr h
  have he := data_inv_set_var data {s with locals := l} r v hr
  exact he.2 (by simpa [set_var] using h)
/- HOL4: ∀L1 L2. listCmp L1 L2 = Equal ⇔ L1 = L2 -/
theorem listCmpEq_correct (L1 L2 : List Nat) : listCmp L1 L2 = .EQUAL ↔ L1 = L2 := by
  induction L1 generalizing L2 with
  | nil => cases L2 <;> simp [listCmp]
  | cons a xs ih =>
      cases L2 with
      | nil => simp [listCmp]
      | cons b ys =>
          by_cases h : a = b
          · subst b
            simpa [listCmp] using ih ys
          · have h' : ¬ b = a := Ne.symm h
            by_cases hba : b < a <;> simp [listCmp, h, h', hba]
/- HOL4: good_cmp listCmp -/
theorem good_cmp_listCmp : HOL.good_cmp listCmp := by
  have heq : ∀ x y : List Nat, listCmp x y = .EQUAL ↔ x = y := by
    intro x y
    induction x generalizing y with
    | nil => cases y <;> simp [listCmp]
    | cons a xs ih =>
        cases y with
        | nil => simp [listCmp]
        | cons b ys =>
            by_cases h : a = b
            · subst b
              simpa [listCmp] using ih ys
            · have h' : ¬ b = a := Ne.symm h
              by_cases hba : b < a <;> simp [listCmp, h, h', hba]
  refine ⟨?_, ?_, antisym_listCmp, ?_, ?_, ?_, ?_⟩
  · intro x; exact (listCmpEq_correct x x).2 rfl
  · intro x y h
    have e : x = y := (heq x y).1 h
    subst y
    exact (heq x x).2 rfl
  · intro x y z hxy hyz
    have e : x = y := (heq x y).1 hxy
    subst y
    exact hyz
  · intro x y z hxy hyz
    have e : y = z := (heq y z).1 hyz
    subst z
    exact hxy
  · intro x y z hxy hyz
    have e1 : x = y := (heq x y).1 hxy
    have e2 : y = z := (heq y z).1 hyz
    subst y; subst z; exact (heq x x).2 rfl
  · intro x y z hxy hyz
    exact transit_listCmp x y z ⟨hxy, hyz⟩
/- HOL4: lookup listCmp k empty = NONE -/
theorem lookup_listCmp_empty {α : Type} (k : List Nat) : balanced_map.lookup listCmp k (balanced_map.empty : balanced_map.Tree (List Nat) α) = none := by
  rfl
/- HOL4: invariant listCmp empty -/
theorem invariant_listCmp_empty {α : Type} : balanced_map.invariant listCmp (balanced_map.empty : balanced_map.Tree (List Nat) α) := by
  simp [balanced_map.empty, balanced_map.invariant]
/- HOL4: ∀data s m. data_inv data s ⇒ data_inv (data with loads_mem := empty) (s with memory := m) -/
theorem data_inv_memory {α C F : Type} (data : knowledge) (s : wordSem.state α C F) (m : HOL.word α → word_loc α) :
  data_inv data s → data_inv {data with loads_mem := balanced_map.empty} {s with memory := m} := by
  intro h
  rcases h with ⟨hw, hi⟩
  rcases hi with ⟨hcan, hlat, hc, ha, hh, hl, hg, hload⟩
  refine ⟨wf_data_loads_wipe data hw, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r v hr; simpa [get_var] using hcan r v hr
  · intro r v hr; simpa [get_var] using hlat r v hr
  · intro n c v hr; simpa using hc n c v hr
  · intro a v hr
    obtain ⟨w, hv, he⟩ := ha a v hr
    refine ⟨w, ?_, ?_⟩
    · simpa [get_var] using hv
    · have hca := (hw.2.2.2.1 a v hr).2
      exact (evaluate_arith_memory a w s m hca).mpr he
  · intro op src v hr
    obtain ⟨w, he, hv⟩ := hh op src v hr
    refine ⟨w, ?_, ?_⟩
    · simpa [word_exp] using he
    · simpa [get_var] using hv
  · intro l v hr; simpa using hl l v hr
  · intro x v hr
    obtain ⟨w, hw, hv⟩ := hg x v hr
    exact ⟨w, by simpa using hw, by simpa [get_var] using hv⟩
  · intro op a ofs v hs hr
    simp [balanced_map.empty, balanced_map.lookup] at hr
/- HOL4: ∀op r a ofs w s1 s2. evaluate (Inst (Mem op r (Addr a ofs)),s1) = (NONE,set_var r w s1) ∧ ¬is_store op ∧ s2.locals = s1.locals ∧ s2.memory = s1.memory ∧ s2.mdomain = s1.mdomain ∧ s2.be = s1.be ⇒ evaluate (Inst (Mem op r (Addr a ofs)),s2) = (NONE,set_var r w s2) -/
theorem evaluate_load_agree {α C F : Type} (op : memop) (r a : Nat) (ofs : Int) (w : word_loc α) (s1 s2 : wordSem.state α C F) :
  evaluate (.Inst (.Mem op r (.Addr a ofs)), s1) = (none, set_var r w s1) ∧ ¬ is_store op ∧
    s2.locals = s1.locals ∧ s2.memory = s1.memory ∧ s2.mdomain = s1.mdomain ∧ s2.be = s1.be →
    evaluate (.Inst (.Mem op r (.Addr a ofs)), s2) = (none, set_var r w s2) := by
  rintro ⟨hv, hs, hl, hm, hd, hb⟩
  have ha : word_exp s2 (.Op .Add [.Var a, .Const ofs]) = word_exp s1 (.Op .Add [.Var a, .Const ofs]) := by
    simp [word_exp, get_var, get_store, hl]
  have load_ext {op : memop} {r a : Nat} {ofs : Int} {w : word_loc α}
      {s t : wordSem.state α C F} (hs : ¬ is_store op)
      (hm : t.memory = s.memory) (hd : t.mdomain = s.mdomain) (hb : t.be = s.be)
      (ha : word_exp t (.Op .Add [.Var a, .Const ofs]) = word_exp s (.Op .Add [.Var a, .Const ofs])) :
      (evaluate (.Inst (.Mem op r (.Addr a ofs)), t) = (none,set_var r w t) ↔
       evaluate (.Inst (.Mem op r (.Addr a ofs)),s) = (none,set_var r w s)) := by
    cases op with
    | Store | Store8 | Store16 | Store32 => simp [is_store] at hs
    | Load =>
      unfold evaluate at *; simp only [wordSem.inst]; rw [ha]
      generalize he : word_exp s (.Op .Add [.Var a, .Const ofs]) = e
      cases e with
      | none => simp
      | some val =>
        cases val with
        | Loc x y => simp
        | Word ad =>
          have hload : mem_load ad t = mem_load ad s := by simp [mem_load, hm, hd]
          simp only [Option.map]; rw [hload]
          generalize hx : mem_load ad s = m
          cases m with
          | none => simp [hx]
          | some x =>
            simp [hx]
            constructor <;> intro h
            · have hs' : set_var r x t = set_var r w t := by exact h
              have ex : x = w := (insert_eq r r x w t.locals).1
                (by simpa [set_var] using congrArg (fun z => z.locals) hs')
              subst x; rfl
            · have hs' : set_var r x s = set_var r w s := by exact h
              have ex : x = w := (insert_eq r r x w s.locals).1
                (by simpa [set_var] using congrArg (fun z => z.locals) hs')
              subst x; rfl
    | Load8 =>
      unfold evaluate at *; simp only [wordSem.inst]; rw [ha]
      generalize he : word_exp s (.Op .Add [.Var a, .Const ofs]) = e
      cases e with
      | none => simp
      | some val =>
        cases val with
        | Loc x y => simp
        | Word ad =>
          have hload : mem_load_byte_aux t.memory t.mdomain t.be ad =
              mem_load_byte_aux s.memory s.mdomain s.be ad := by simp [hm, hd, hb]
          simp only [Option.map]; rw [hload]
          generalize hx : mem_load_byte_aux s.memory s.mdomain s.be ad = m
          cases m with
          | none => simp [hx]
          | some x =>
            simp [hx]
            constructor <;> intro h
            · have hs' : set_var r (.Word (HOL.w2w x)) t = set_var r w t := by exact h
              have ex : .Word (HOL.w2w x) = w := (insert_eq r r (.Word (HOL.w2w x)) w t.locals).1
                (by simpa [set_var] using congrArg (fun z => z.locals) hs')
              rw [← ex]
            · have hs' : set_var r (.Word (HOL.w2w x)) s = set_var r w s := by exact h
              have ex : .Word (HOL.w2w x) = w := (insert_eq r r (.Word (HOL.w2w x)) w s.locals).1
                (by simpa [set_var] using congrArg (fun z => z.locals) hs')
              rw [← ex]
    | Load16 => simp [wordSem.evaluate, wordSem.inst] at hs ⊢
    | Load32 =>
      unfold evaluate at *; simp only [wordSem.inst]; rw [ha]
      generalize he : word_exp s (.Op .Add [.Var a, .Const ofs]) = e
      cases e with
      | none => simp
      | some val =>
        cases val with
        | Loc x y => simp
        | Word ad =>
          have hload : mem_load_32 t.memory t.mdomain t.be ad =
              mem_load_32 s.memory s.mdomain s.be ad := by simp [hm, hd, hb]
          simp only [Option.map]; rw [hload]
          generalize hx : mem_load_32 s.memory s.mdomain s.be ad = m
          cases m with
          | none => simp [hx]
          | some x =>
            simp [hx]
            constructor <;> intro h
            · have hs' : set_var r (.Word (HOL.w2w x)) t = set_var r w t := by exact h
              have ex : .Word (HOL.w2w x) = w := (insert_eq r r (.Word (HOL.w2w x)) w t.locals).1
                (by simpa [set_var] using congrArg (fun z => z.locals) hs')
              rw [← ex]
            · have hs' : set_var r (.Word (HOL.w2w x)) s = set_var r w s := by exact h
              have ex : .Word (HOL.w2w x) = w := (insert_eq r r (.Word (HOL.w2w x)) w s.locals).1
                (by simpa [set_var] using congrArg (fun z => z.locals) hs')
              rw [← ex]
  exact (load_ext (op := op) (r := r) (a := a) (ofs := ofs) (w := w) (s := s1) (t := s2) hs hm hd hb ha).mpr hv

/- HOL4: ∀data s1 s2. data_inv data s1 ∧ s2.locals = s1.locals ∧ s2.store = s1.store ∧ s2.memory = s1.memory ∧ s2.mdomain = s1.mdomain ∧ s2.be = s1.be ⇒ data_inv data s2 -/
theorem data_inv_state_agree {α C F : Type} (data : knowledge) (s1 s2 : wordSem.state α C F) :
  data_inv data s1 ∧ s2.locals = s1.locals ∧ s2.store = s1.store ∧ s2.memory = s1.memory ∧
    s2.mdomain = s1.mdomain ∧ s2.be = s1.be → data_inv data s2 := by
  rintro ⟨⟨hw, hi⟩, hl, hst, hm, hd, hb⟩
  rcases hi with ⟨hcan, hlat, hc, ha, hh, hlc, hg, hload⟩
  refine ⟨hw, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r v hr; simpa [get_var, hl] using hcan r v hr
  · intro r v hr; simpa [get_var, hl] using hlat r v hr
  · intro n c v hr; simpa [hl] using hc n c v hr
  · intro a v hr
    obtain ⟨w, hv, he⟩ := ha a v hr
    refine ⟨w, ?_, ?_⟩
    · simpa [get_var, hl] using hv
    · exact evaluate_arith_agree a w s1 s2
        ⟨he, (by exact (hw.2.2.2.1 a v hr).2), hl⟩
  · intro op src v hr
    obtain ⟨w, he, hv⟩ := hh op src v hr
    refine ⟨w, ?_, ?_⟩
    · simpa [word_exp, get_var, get_store, hl, hst] using he
    · simpa [get_var, hl] using hv
  · intro l v hr; simpa [hl] using hlc l v hr
  · intro x v hr
    obtain ⟨w, hw', hv⟩ := hg x v hr
    exact ⟨w, by simpa [hst] using hw', by simpa [get_var, hl] using hv⟩
  · intro op a ofs v hs hr
    obtain ⟨w, hv, he⟩ := hload op a ofs v hs hr
    refine ⟨w, ?_, ?_⟩
    · simpa [get_var, hl] using hv
    · intro r
      exact evaluate_load_agree op r a ofs w s1 s2 ⟨he r, hs, hl, hm, hd, hb⟩
/- HOL4: ∀data s c td. data_inv data s ⇒ data_inv data (s with <|clock := c; termdep := td|> ) -/
theorem data_inv_clock {α C F : Type} (data : knowledge) (s : wordSem.state α C F) (c td : Nat) : data_inv data s → data_inv data {s with clock := c, termdep := td} := by
  intro h
  exact data_inv_state_agree data s {s with clock := c, termdep := td}
    ⟨h, rfl, rfl, rfl, rfl, rfl⟩
/- HOL4: (data_inv data (s with ptr_eq_oracle := po) ⇔ data_inv data s) ∧ (data_inv data (s with ptr_eq_rel := prel) ⇔ data_inv data s) -/
theorem data_inv_with_ptr_eq_const {α C F : Type} (data : knowledge) (s : wordSem.state α C F)
    (po : Option (Nat → Nat → Prop))
    (prel : (HOL.word α → word_loc α) → HOL.set (HOL.word α) → HOL.fmap store_name (word_loc α) → HOL.word α → HOL.word α → Prop) :
  (data_inv data {s with ptr_eq_oracle := po} ↔ data_inv data s) ∧
  (data_inv data {s with ptr_eq_rel := prel} ↔ data_inv data s) := by
  constructor
  · constructor
    · intro h
      exact data_inv_state_agree data {s with ptr_eq_oracle := po} s ⟨h, rfl, rfl, rfl, rfl, rfl⟩
    · intro h
      exact data_inv_state_agree data s {s with ptr_eq_oracle := po} ⟨h, rfl, rfl, rfl, rfl, rfl⟩
  · constructor
    · intro h
      exact data_inv_state_agree data {s with ptr_eq_rel := prel} s ⟨h, rfl, rfl, rfl, rfl, rfl⟩
    · intro h
      exact data_inv_state_agree data s {s with ptr_eq_rel := prel} ⟨h, rfl, rfl, rfl, rfl, rfl⟩
/- HOL4: ∀m2 m1 acc. invariant listCmp m2 ∧ invariant listCmp m1 ∧ invariant listCmp acc ⇒ invariant listCmp (bm_inter_eq_acc m2 m1 acc) ∧ ∀ks. FLOOKUP (to_fmap listCmp (bm_inter_eq_acc m2 m1 acc)) ks = case FLOOKUP (to_fmap listCmp m1) ks of NONE => FLOOKUP (to_fmap listCmp acc) ks | SOME v => if FLOOKUP (to_fmap listCmp m2) ks = SOME v then SOME v else FLOOKUP (to_fmap listCmp acc) ks -/
theorem bm_inter_eq_acc_thm {α : Type} (m2 m1 acc : balanced_map.Tree (List Nat) α) :
  balanced_map.invariant listCmp m2 ∧ balanced_map.invariant listCmp m1 ∧ balanced_map.invariant listCmp acc →
    balanced_map.invariant listCmp (bm_inter_eq_acc m2 m1 acc) ∧
    (∀ ks, HOL.FLOOKUP (balanced_map.to_fmap listCmp (bm_inter_eq_acc m2 m1 acc)) ks =
      match HOL.FLOOKUP (balanced_map.to_fmap listCmp m1) ks with
      | none => HOL.FLOOKUP (balanced_map.to_fmap listCmp acc) ks
      | some v => if HOL.FLOOKUP (balanced_map.to_fmap listCmp m2) ks = some v then some v
                  else HOL.FLOOKUP (balanced_map.to_fmap listCmp acc) ks) := by
  rintro ⟨h2, h1, ha⟩
  exact ⟨(Aux.M13PartE.interAcc m2 m1 acc h1 ha).1, Aux.M13PartE.interAccFmap m2 m1 acc h2 h1 ha⟩
/- HOL4: ∀m1 m2. invariant listCmp m1 ∧ invariant listCmp m2 ⇒ invariant listCmp (bm_inter_eq m1 m2) -/
theorem invariant_bm_inter_eq {α : Type} (m1 m2 : balanced_map.Tree (List Nat) α) :
  balanced_map.invariant listCmp m1 ∧ balanced_map.invariant listCmp m2 →
    balanced_map.invariant listCmp (bm_inter_eq m1 m2) := by
  rintro ⟨h1, _⟩
  exact (Aux.M13PartE.interEq m1 m2 h1).1
/- HOL4: ∀m1 m2 k v. invariant listCmp m1 ∧ invariant listCmp m2 ⇒ (lookup listCmp k (bm_inter_eq m1 m2) = SOME v ⇔ lookup listCmp k m1 = SOME v ∧ lookup listCmp k m2 = SOME v) -/
theorem lookup_bm_inter_eq {α : Type} (m1 m2 : balanced_map.Tree (List Nat) α) (k : List Nat) (v : α) :
  balanced_map.invariant listCmp m1 ∧ balanced_map.invariant listCmp m2 →
    (balanced_map.lookup listCmp k (bm_inter_eq m1 m2) = some v ↔
      balanced_map.lookup listCmp k m1 = some v ∧ balanced_map.lookup listCmp k m2 = some v) := by
  rintro ⟨h1, _⟩
  exact (Aux.M13PartE.interEq m1 m2 h1).2 k v
/- HOL4: ∀l P. ALL_DISTINCT (MAP FST l) ⇒ ALL_DISTINCT (MAP FST (FILTER P l)) -/
theorem ALL_DISTINCT_MAP_FST_FILTER {α β : Type} (l : List (α × β)) (P : α × β → Prop) :
  HOL.ALL_DISTINCT (l.map Prod.fst) → HOL.ALL_DISTINCT ((l.filter P).map Prod.fst) := by
  induction l with
  | nil => simp
  | cons p ps ih =>
      intro h
      by_cases hp : P p
      · simp only [List.filter, hp, List.map_cons, HOL.ALL_DISTINCT] at *
        exact ⟨fun hm =>
          h.1 (by
            rcases List.mem_map.mp hm with ⟨q, hq, hqf⟩
            rcases List.mem_filter.mp hq with ⟨hq', _⟩
            exact List.mem_map.mpr ⟨q, hq', hqf⟩), ih h.2⟩
      · simpa [List.filter, hp] using ih h.2
/- HOL4: ∀d1 d2 s. wf_data d1 ∧ wf_data d2 ∧ sem_inv d1 s ⇒ data_inv (merge_data d1 d2) s -/
theorem data_inv_merge_l {α C F : Type} (d1 d2 : knowledge) (s : wordSem.state α C F) :
  wf_data d1 ∧ wf_data d2 ∧ sem_inv d1 s → data_inv (merge_data d1 d2) s := by
  rintro ⟨h1, h2, hs⟩
  exact ⟨Aux.M13PartE.wfMerge h1 h2, Aux.M13PartE.semMergeL h1 hs⟩
/- HOL4: ∀d1 d2 s. wf_data d1 ∧ wf_data d2 ∧ sem_inv d2 s ⇒ data_inv (merge_data d1 d2) s -/
theorem data_inv_merge_r {α C F : Type} (d1 d2 : knowledge) (s : wordSem.state α C F) :
  wf_data d1 ∧ wf_data d2 ∧ sem_inv d2 s → data_inv (merge_data d1 d2) s := by
  rintro ⟨h1, h2, hs⟩
  exact ⟨Aux.M13PartE.wfMerge h1 h2, Aux.M13PartE.semMergeR h1 hs⟩
/- HOL4: ∀k i v m. invariant listCmp m ⇒ invariant listCmp (insert listCmp i v m) ∧ lookup listCmp k (insert listCmp i v m) = if k = i then SOME v else lookup listCmp k m -/
theorem lookup_insert_listCmp {α : Type} (k i : List Nat) (v : α) (m : balanced_map.Tree (List Nat) α) :
  balanced_map.invariant listCmp m →
    balanced_map.invariant listCmp (balanced_map.insert listCmp i v m) ∧
      balanced_map.lookup listCmp k (balanced_map.insert listCmp i v m) =
        (if k = i then some v else balanced_map.lookup listCmp k m) := by
  exact Aux.M13PartE.treeInsert k i v m
/- HOL4: (register_read data r).instrs_mem = data.instrs_mem ∧ (register_read data r).to_latest = data.to_latest ∧ (register_read data r).gets_mem = data.gets_mem ∧ (register_read data r).loads_mem = data.loads_mem -/
theorem register_read_simps (data : knowledge) (r : Nat) :
  (register_read data r).instrs_mem = data.instrs_mem ∧
  (register_read data r).to_latest = data.to_latest ∧
  (register_read data r).gets_mem = data.gets_mem ∧
  (register_read data r).loads_mem = data.loads_mem := by
  unfold register_read
  split <;> simp
/- HOL4: ∀rs data. (register_reads data rs).instrs_mem = data.instrs_mem ∧ (register_reads data rs).to_latest = data.to_latest ∧ (register_reads data rs).gets_mem = data.gets_mem ∧ (register_reads data rs).loads_mem = data.loads_mem -/
theorem register_reads_simps (rs : List Nat) (data : knowledge) :
  (register_reads data rs).instrs_mem = data.instrs_mem ∧
  (register_reads data rs).to_latest = data.to_latest ∧
  (register_reads data rs).gets_mem = data.gets_mem ∧
  (register_reads data rs).loads_mem = data.loads_mem := by
  induction rs generalizing data with
  | nil => simp [register_reads]
  | cons r rs ih =>
      have h0 := register_read_simps data r
      have h1 := ih (register_read data r)
      simp only [register_reads]
      exact ⟨h1.1.trans h0.1, h1.2.1.trans h0.2.1, h1.2.2.1.trans h0.2.2.1,
        h1.2.2.2.trans h0.2.2.2⟩
/- HOL4: lookup x (register_read data r).to_canonical = if x = r ∧ ¬EVEN r ∧ lookup r data.to_canonical = NONE then SOME r else lookup x data.to_canonical -/
theorem lookup_register_read (x r : Nat) (data : knowledge) :
  sptree.lookup x (register_read data r).to_canonical =
    (if x = r ∧ ¬ HOL.EVEN r ∧ sptree.lookup r data.to_canonical = none then some r else sptree.lookup x data.to_canonical) := by
  unfold register_read
  split
  · rename_i h
    unfold keep_data at h
    have hn : sptree.lookup r data.to_canonical = none := by simpa using h.2
    by_cases hx : x = r <;> simp [Aux.lookup_insert, h.1, hn, hx]
  · rename_i h
    by_cases hx : x = r
    · subst x
      by_cases he : HOL.EVEN r
      · simp [he]
      · by_cases hn : sptree.lookup r data.to_canonical = none
        · exfalso
          apply h
          exact ⟨he, by simp [keep_data, hn]⟩
        · simp [he, hn]
    · simp [hx]
/- HOL4: ∀rs data x. lookup x (register_reads data rs).to_canonical = if MEM x rs ∧ ¬EVEN x ∧ lookup x data.to_canonical = NONE then SOME x else lookup x data.to_canonical -/
theorem lookup_register_reads (rs : List Nat) (data : knowledge) (x : Nat) :
  sptree.lookup x (register_reads data rs).to_canonical =
    (if x ∈ rs ∧ ¬ HOL.EVEN x ∧ sptree.lookup x data.to_canonical = none then some x else sptree.lookup x data.to_canonical) := by
  induction rs generalizing data with
  | nil => simp [register_reads]
  | cons r rs ih =>
      rw [register_reads, ih]
      rw [lookup_register_read]
      by_cases hxr : x = r <;> by_cases hxs : x ∈ rs <;>
        by_cases he : HOL.EVEN x <;> by_cases hn : sptree.lookup x data.to_canonical = none <;>
        simp_all [hxr, hxs, he, hn]
/- HOL4: ∀data s x y. data_inv data s ∧ lookup x data.to_canonical = NONE ∧ lookup y (insert x y data.to_canonical) = SOME y ∧ ODD x ∧ ODD y ∧ get_var x s = get_var y s ⇒ data_inv (data with to_canonical := insert x y data.to_canonical) s -/
theorem data_inv_insert_to_canonical {α C F : Type} (data : knowledge) (s : wordSem.state α C F) (x y : Nat) :
  data_inv data s ∧ sptree.lookup x data.to_canonical = none ∧
    sptree.lookup y (sptree.insert x y data.to_canonical) = some y ∧ HOL.ODD x ∧ HOL.ODD y ∧
    get_var x s = get_var y s →
      data_inv {data with to_canonical := sptree.insert x y data.to_canonical} s := by
  rintro ⟨⟨hw, hi⟩, hx, hy, ox, oy, he⟩
  exact ⟨Aux.M13PartE.wfCanon hw x y (by simp [hx]) hy ox oy, Aux.M13PartE.semCanon hi x y he⟩
/- HOL4: ∀data s x y. data_inv data s ∧ x ∈ domain data.to_canonical ∧ y ∈ domain data.to_canonical ∧ get_var x s = get_var y s ⇒ data_inv (data with to_latest := insert x y data.to_latest) s -/
theorem data_inv_insert_to_latest {α C F : Type} (data : knowledge) (s : wordSem.state α C F) (x y : Nat) :
  data_inv data s ∧ sptree.domain data.to_canonical x ∧ sptree.domain data.to_canonical y ∧
    get_var x s = get_var y s →
      data_inv {data with to_latest := sptree.insert x y data.to_latest} s := by
  rintro ⟨⟨hw, hi⟩, hdx, hdy, hxy⟩
  rcases hw with ⟨hcan, hlat, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  have hw' : wf_data {data with to_latest := sptree.insert x y data.to_latest} := by
    refine ⟨hcan, ?_, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    intro r v hr
    rw [Aux.lookup_insert] at hr
    by_cases hxr : r = x
    · subst r
      have hv : v = y := by simpa using hr.symm
      simpa [hv] using And.intro hdx hdy
    · have hrv : sptree.lookup r data.to_latest = some v := by simpa [hxr] using hr
      exact hlat r v hrv
  have hi' : sem_inv {data with to_latest := sptree.insert x y data.to_latest} s := by
    rcases hi with ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩
    refine ⟨i1, ?_, i3, i4, i5, i6, i7, i8⟩
    intro r v hr
    rw [Aux.lookup_insert] at hr
    by_cases hxr : r = x
    · subst r
      have hv : v = y := by simpa using hr.symm
      simpa [hv] using hxy
    · have hrv : sptree.lookup r data.to_latest = some v := by simpa [hxr] using hr
      exact i2 r v hrv
  exact ⟨hw', hi'⟩
/- HOL4: ∀data s name v w. data_inv data s ∧ lookup v data.to_canonical = NONE ∧ ODD v ∧ ALOOKUP data.gets_mem name = NONE ∧ FLOOKUP s.store name = SOME w ∧ get_var v s = SOME w ⇒ data_inv (data with <|to_canonical := insert v v data.to_canonical; to_latest := insert v v data.to_latest; gets_mem := (name,v)::data.gets_mem|>) s -/
theorem data_inv_insert_gets {α C F : Type} (data : knowledge) (s : wordSem.state α C F)
    (name : store_name) (v : Nat) (w : word_loc α) :
  data_inv data s ∧ sptree.lookup v data.to_canonical = none ∧ HOL.ODD v ∧
    HOL.ALOOKUP data.gets_mem name = none ∧ HOL.FLOOKUP s.store name = some w ∧ get_var v s = some w →
      data_inv {{ {data with to_canonical := sptree.insert v v data.to_canonical} with
        to_latest := sptree.insert v v data.to_latest} with gets_mem := (name, v) :: data.gets_mem} s := by
  rintro ⟨hdata, hvnone, hodd, hname, hstore, hvar⟩
  have hcan : data_inv {data with to_canonical := sptree.insert v v data.to_canonical} s := by
    apply data_inv_insert_to_canonical data s v v
    refine ⟨hdata, hvnone, ?_, hodd, hodd, ?_⟩
    · simp [Aux.lookup_insert_same]
    · rfl
  have hlatest : data_inv {{data with to_canonical := sptree.insert v v data.to_canonical} with
      to_latest := sptree.insert v v data.to_latest} s := by
    apply data_inv_insert_to_latest {data with to_canonical := sptree.insert v v data.to_canonical} s v v
    refine ⟨hcan, ?_, ?_, rfl⟩
    · exact (Aux.domain_iff _ _).mpr ⟨v, Aux.lookup_insert_same _ _ _⟩
    · exact (Aux.domain_iff _ _).mpr ⟨v, Aux.lookup_insert_same _ _ _⟩
  exact ⟨Aux.M13PartE.wfGets hlatest.1 name v hname (Aux.lookup_insert_same _ _ _),
    Aux.M13PartE.semGets hlatest.2 name v w hstore hvar⟩
/- HOL4: ∀data s x. data_inv data s ⇒ data_inv (data with gets_mem := FILTER (λ(m,n). m ≠ x) data.gets_mem) s -/
theorem data_inv_filter_gets {α C F : Type} (data : knowledge) (s : wordSem.state α C F) (x : store_name) :
  data_inv data s → data_inv {data with gets_mem := data.gets_mem.filter (fun p => p.1 ≠ x)} s := by
  intro h
  rcases h with ⟨hw, hi⟩
  rcases hw with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩
  have hf : ∀ y v,
      HOL.ALOOKUP (data.gets_mem.filter (fun p => p.1 ≠ x)) y = some v →
        HOL.ALOOKUP data.gets_mem y = some v := by
    intro y v hv
    have hm : (y,v) ∈ data.gets_mem.filter (fun p => p.1 ≠ x) := Aux.ALOOKUP_some_mem _ _ _ hv
    have hm' : (y,v) ∈ data.gets_mem := (List.mem_filter.mp hm).1
    exact (misc.MEM_ALOOKUP data.gets_mem y v h7).1 hm'
  have hw' : wf_data {data with gets_mem := data.gets_mem.filter (fun p => p.1 ≠ x)} := by
    refine ⟨h1,h2,h3,h4,h5,?_,?_,h8,h9,h10,h11⟩
    · intro y v hv
      exact h6 y v (hf y v hv)
    · simpa using ALL_DISTINCT_MAP_FST_FILTER data.gets_mem (fun p => p.1 ≠ x) h7
  have hi' : sem_inv {data with gets_mem := data.gets_mem.filter (fun p => p.1 ≠ x)} s := by
    rcases hi with ⟨i1,i2,i3,i4,i5,i6,i7,i8⟩
    refine ⟨i1,i2,i3,i4,i5,i6,?_,i8⟩
    intro y v hv
    exact i7 y v (hf y v hv)
  exact ⟨hw',hi'⟩
/- HOL4: ∀data s x h w. data_inv data s ∧ ALOOKUP data.gets_mem x = NONE ∧ lookup h data.to_canonical = SOME h ∧ FLOOKUP s.store x = SOME w ∧ get_var h s = SOME w ⇒ data_inv (data with gets_mem := (x,h)::data.gets_mem) s -/
theorem data_inv_cons_gets {α C F : Type} (data : knowledge) (s : wordSem.state α C F)
    (x : store_name) (h : Nat) (w : word_loc α) :
  data_inv data s ∧ HOL.ALOOKUP data.gets_mem x = none ∧ sptree.lookup h data.to_canonical = some h ∧
    HOL.FLOOKUP s.store x = some w ∧ get_var h s = some w →
      data_inv {data with gets_mem := (x, h) :: data.gets_mem} s := by
  rintro ⟨⟨hw, hi⟩, hnone, hcanh, hstore, hvar⟩
  rcases hw with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩
  have hnot : x ∉ data.gets_mem.map Prod.fst := by
    exact (Aux.ALOOKUP_none_iff data.gets_mem x).mp hnone
  have hw' : wf_data {data with gets_mem := (x,h) :: data.gets_mem} := by
    refine ⟨h1,h2,h3,h4,h5,?_,?_,h8,h9,h10,h11⟩
    · intro y v hv
      simp only [HOL.ALOOKUP] at hv
      by_cases hy : y = x
      · subst y
        have hv' : v = h := by simpa using hv.symm
        subst v
        exact hcanh
      · simp [Ne.symm hy] at hv
        exact h6 y v hv
    · simpa [HOL.ALL_DISTINCT, hnot] using h7
  have hi' : sem_inv {data with gets_mem := (x,h) :: data.gets_mem} s := by
    rcases hi with ⟨i1,i2,i3,i4,i5,i6,i7,i8⟩
    refine ⟨i1,i2,i3,i4,i5,i6,?_,i8⟩
    intro y v hv
    simp only [HOL.ALOOKUP] at hv
    by_cases hy : y = x
    · subst y
      have hv' : v = h := by simpa using hv.symm
      subst v
      exact ⟨w, hstore, hvar⟩
    · simp [Ne.symm hy] at hv
      exact i7 y v hv
  exact ⟨hw',hi'⟩
/- HOL4: ∀data s x w. data_inv data s ∧ x ≠ CurrHeap ∧ ALOOKUP data.gets_mem x = NONE ⇒ data_inv data (set_store x w s) -/
theorem data_inv_set_store {α C F : Type} (data : knowledge) (s : wordSem.state α C F)
    (x : store_name) (w : word_loc α) :
  data_inv data s ∧ x ≠ .CurrHeap ∧ HOL.ALOOKUP data.gets_mem x = none →
    data_inv data (set_store x w s) := by
  rintro ⟨⟨hw, hi⟩, hxc, hnone⟩
  rcases hi with ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩
  refine ⟨hw, ?_⟩
  refine ⟨i1, i2, i3, ?_, ?_, i6, ?_, ?_⟩
  · intro a v ha
    obtain ⟨z, hz, he⟩ := i4 a v ha
    refine ⟨z, ?_, ?_⟩
    · simpa [get_var, set_store] using hz
    · exact evaluate_arith_agree a z s (set_store x w s) ⟨he, (hw.2.2.2.1 a v ha).2, rfl⟩
  · intro op src v ha
    obtain ⟨z, he, hz⟩ := i5 op src v ha
    have hcurr : get_store .CurrHeap (set_store x w s) = get_store .CurrHeap s := by
      simp [set_store, get_store, HOL.FLOOKUP, HOL.FUPDATE, hxc, Ne.symm hxc]
    refine ⟨z, ?_, ?_⟩
    · simpa [word_exp, get_var, get_store, set_store, HOL.FLOOKUP, HOL.FUPDATE, hxc, Ne.symm hxc] using he
    · simpa [get_var, set_store] using hz
  · intro y v hy
    have hxy : y ≠ x := by
      intro e
      subst y
      rw [hnone] at hy
      cases hy
    have hstore : get_store y (set_store x w s) = get_store y s := by
      simp [set_store, get_store, HOL.FLOOKUP, HOL.FUPDATE, hxy]
    obtain ⟨z, hz, hv⟩ := i7 y v hy
    exact ⟨z, by simpa [set_store, get_store, HOL.FLOOKUP, HOL.FUPDATE, hxy] using hz,
      by simpa [get_var] using hv⟩
  · intro op a ofs v hs ha
    obtain ⟨z, hz, he⟩ := i8 op a ofs v hs ha
    refine ⟨z, ?_, ?_⟩
    · simpa [get_var, set_store] using hz
    · intro r
      exact evaluate_load_agree op r a ofs z s (set_store x w s) ⟨he r, hs, rfl, rfl, rfl, rfl⟩
/- HOL4: ∀data s v. data_inv data s ∧ ODD v ⇒ data_inv (data with to_canonical := insert v (lookup_any v data.to_canonical v) data.to_canonical) s -/
theorem data_inv_reinsert_canonical {α C F : Type} (data : knowledge) (s : wordSem.state α C F) (v : Nat) :
  data_inv data s ∧ HOL.ODD v →
    data_inv {data with to_canonical := sptree.insert v (lookup_any v data.to_canonical v) data.to_canonical} s := by
  rintro ⟨⟨hw, hi⟩, ho⟩
  refine ⟨(Aux.M13PartE.wfReinsert hw v ho).1, Aux.M13PartE.semCanon hi v _ ?_⟩
  exact (canonicalRegs_correct data v s ⟨hw, hi⟩).symm
/- HOL4: empty_data with loads_mem := empty = empty_data -/
theorem empty_data_loads_wipe : {empty_data with loads_mem := balanced_map.empty} = empty_data := by
  rfl
/- HOL4: lookup r empty_data.to_canonical = NONE -/
theorem lookup_empty_data (r : Nat) : sptree.lookup r empty_data.to_canonical = none := by
  exact Aux.lookup_LN r
/- HOL4: ∀data s r. data_inv data s ⇒ data_inv (register_read data r) s -/
theorem data_inv_register_read {α C F : Type} (data : knowledge) (s : wordSem.state α C F) (r : Nat) :
  data_inv data s → data_inv (register_read data r) s := by
  intro h
  have parity : ∀ n : Nat, (HOL.EVEN n ↔ ¬ HOL.ODD n) ∧ (HOL.ODD n ↔ ¬ HOL.EVEN n) := by
    intro n
    induction n with
    | zero => simp [HOL.EVEN, HOL.ODD]
    | succ n ih =>
        simp only [HOL.EVEN, HOL.ODD]
        constructor
        · constructor
          · intro h hn
            exact h (ih.1.mpr hn)
          · intro h hn
            exact h (ih.1.mp hn)
        · constructor
          · intro h he
            exact h (ih.2.mpr he)
          · intro h he
            exact h (ih.2.mp he)
  unfold register_read
  split
  · rename_i hr
    apply data_inv_insert_to_canonical data s r r
    refine ⟨h, ?_, ?_, ?_, ?_, rfl⟩
    · simpa [keep_data] using hr.2
    · simp [Aux.lookup_insert_same]
    · exact parity r |>.2.mpr hr.1
    · exact parity r |>.2.mpr hr.1
  · exact h
/- HOL4: ∀rs data s. data_inv data s ⇒ data_inv (register_reads data rs) s -/
theorem data_inv_register_reads {α C F : Type} (rs : List Nat) (data : knowledge) (s : wordSem.state α C F) :
  data_inv data s → data_inv (register_reads data rs) s := by
  induction rs generalizing data with
  | nil => simpa [register_reads]
  | cons r rs ih =>
      intro h
      apply ih (data := register_read data r)
      exact data_inv_register_read data s r h
/- HOL4: ∀ws data r. lookup r data.to_canonical = NONE ⇒ lookup r (invalidate_regs data ws).to_canonical = NONE -/
theorem lookup_invalidate_regs_mono (ws : List Nat) (data : knowledge) (r : Nat) :
  sptree.lookup r data.to_canonical = none → sptree.lookup r (invalidate_regs data ws).to_canonical = none := by
  intro hr
  induction ws generalizing data with
  | nil => simpa [invalidate_regs] using hr
  | cons w ws ih =>
      apply ih
      unfold invalidate_data
      by_cases h : keep_data data.to_canonical w
      · simp [h, hr]
      · simp [h, empty_data, Aux.lookup_LN]
/- HOL4: ∀ws data r. MEM r ws ⇒ lookup r (invalidate_regs data ws).to_canonical = NONE -/
theorem lookup_invalidate_regs (ws : List Nat) (data : knowledge) (r : Nat) :
  r ∈ ws → sptree.lookup r (invalidate_regs data ws).to_canonical = none := by
  intro hr
  induction ws generalizing data with
  | nil => simp at hr
  | cons w ws ih =>
      unfold invalidate_regs
      by_cases hwr : r = w
      · subst r
        unfold invalidate_data
        by_cases h : keep_data data.to_canonical w
        · have hnone : sptree.lookup w data.to_canonical = none := by simpa [keep_data] using h
          simpa [h] using lookup_invalidate_regs_mono ws data w hnone
        · simpa [h, empty_data, Aux.lookup_LN] using
            lookup_invalidate_regs_mono ws empty_data w (lookup_empty_data w)
      · apply ih
        exact (List.mem_cons.mp hr).resolve_left hwr
/- HOL4: ∀ws data s. data_inv data s ⇒ data_inv (invalidate_regs data ws) s -/
theorem data_inv_invalidate_regs {α C F : Type} (ws : List Nat) (data : knowledge) (s : wordSem.state α C F) :
  data_inv data s → data_inv (invalidate_regs data ws) s := by
  induction ws generalizing data with
  | nil => simpa [invalidate_regs]
  | cons r ws ih =>
      intro h
      unfold invalidate_regs invalidate_data
      split
      · exact ih (data := data) h
      · exact ih (data := empty_data) (data_inv_empty s)
/- HOL4: ∀data v x s. data_inv data (set_fp_var v x s) = data_inv data s -/
theorem data_inv_set_fp_var {α C F : Type} (data : knowledge) (v x : Nat) (s : wordSem.state α C F) :
  data_inv data (set_fp_var v x s) ↔ data_inv data s := by
  constructor
  · intro h
    exact data_inv_state_agree data (set_fp_var v x s) s ⟨h, rfl, rfl, rfl, rfl, rfl⟩
  · intro h
    exact data_inv_state_agree data s (set_fp_var v x s) ⟨h, rfl, rfl, rfl, rfl, rfl⟩
/- HOL4: s with locals := insert r v l = set_var r v (s with locals := l) -/
theorem with_locals_insert {α C F : Type} (s : wordSem.state α C F) (r : Nat) (v : word_loc α)
    (l : HOL.num_map (word_loc α)) :
  {s with locals := sptree.insert r v l} = set_var r v {s with locals := l} := by rfl
/- HOL4: ∀xs ys data s l. EVERY (λx. lookup x data.to_canonical = NONE) xs ⇒ (data_inv data (s with locals := alist_insert xs ys l) ⇔ data_inv data (s with locals := l)) -/
theorem data_inv_alist_insert_locals {α C F : Type} (xs : List Nat) (ys : List (word_loc α))
    (data : knowledge) (s : wordSem.state α C F) (l : HOL.num_map (word_loc α)) :
  HOL.EVERY (fun x => sptree.lookup x data.to_canonical = none) xs →
    (data_inv data {s with locals := sptree.alist_insert xs ys l} ↔ data_inv data {s with locals := l}) := by
  induction xs generalizing ys l with
  | nil => simp [sptree.alist_insert]
  | cons x xs ih =>
    cases ys with
    | nil => simp [sptree.alist_insert]
    | cons y ys =>
      intro h
      simp only [HOL.EVERY] at h
      have hx : sptree.lookup x data.to_canonical = none := h.1
      have hxs := ih ys l h.2
      change data_inv data {s with locals := sptree.insert x y (sptree.alist_insert xs ys l)} ↔
        data_inv data {s with locals := l}
      rw [with_locals_insert]
      rw [data_inv_set_var data {s with locals := sptree.alist_insert xs ys l} x y hx]
      exact hxs
/- HOL4: ∀xs ys data s. EVERY (λx. lookup x data.to_canonical = NONE) xs ⇒ (data_inv data (set_vars xs ys s) ⇔ data_inv data s) -/
theorem data_inv_set_vars {α C F : Type} (xs : List Nat) (ys : List (word_loc α))
    (data : knowledge) (s : wordSem.state α C F) :
  HOL.EVERY (fun x => sptree.lookup x data.to_canonical = none) xs →
    (data_inv data (set_vars xs ys s) ↔ data_inv data s) := by
  intro h
  exact data_inv_alist_insert_locals xs ys data s s.locals h
/- HOL4: ∀pri r k w s. get_var k s = SOME w ⇒ evaluate (Move pri [(r,k)],s) = (NONE,set_var r w s) -/
theorem evaluate_Move1 {α C F : Type} (pri r k : Nat) (w : word_loc α) (s : wordSem.state α C F) :
  get_var k s = some w → evaluate (.Move pri [(r, k)], s) = (none, set_var r w s) := by
  intro h
  simp [evaluate, HOL.ALL_DISTINCT, get_vars, set_vars, sptree.alist_insert, with_locals_insert, h]
/- HOL4: ∀a1 a2. can_mem_arith a1 ∧ arithToNumList a1 = arithToNumList a2 ⇒ can_mem_arith a2 ∧ arithReads a2 = arithReads a1 ∧ ∀s w. evaluate (Inst (Arith a1),s) = (NONE,set_var (firstRegOfArith a1) w s) ⇒ evaluate (Inst (Arith a2),s) = (NONE,set_var (firstRegOfArith a2) w s) -/
theorem arith_keys_eq {α C F : Type} (a1 a2 : arith) :
  can_mem_arith a1 ∧ arithToNumList a1 = arithToNumList a2 →
    can_mem_arith a2 ∧ arithReads a2 = arithReads a1 ∧
      ∀ (s : wordSem.state α C F) (w : word_loc α),
      evaluate (.Inst (.Arith a1), s) = (none, set_var (firstRegOfArith a1) w s) →
          evaluate (.Inst (.Arith a2), s) = (none, set_var (firstRegOfArith a2) w s) := by
  rintro ⟨hc, hk⟩
  have hk' := fun s => (Aux.M13PartF.arith_keys (α := α) (C := C) (F := F) a1 a2 hc hk).2.2 s
  have hc' := (Aux.M13PartF.arith_keys (α := α) (C := C) (F := F) a1 a2 hc hk).1
  refine ⟨hc', (Aux.M13PartF.arith_keys (α := α) (C := C) (F := F) a1 a2 hc hk).2.1, ?_⟩
  intro s w h
  rw [Aux.M13PartF.eval_aval a1 s w hc] at h
  rw [Aux.M13PartF.eval_aval a2 s w hc', hk', h]
/- HOL4: ∀data s r n w. data_inv data s ∧ lookup r data.to_canonical = SOME r ∧ lookup r s.locals = SOME (Word (i2w w)) ⇒ data_inv (data with instrs_mem := insert listCmp (instToNumList (Const n w)) r data.instrs_mem) s -/
theorem data_inv_insert_instrs_Const {α C F : Type} (data : knowledge) (s : wordSem.state α C F) (r n : Nat) (w : Int) :
  data_inv data s ∧ sptree.lookup r data.to_canonical = some r ∧
    sptree.lookup r s.locals = some (.Word (HOL.i2w w)) →
      data_inv {data with instrs_mem := balanced_map.insert listCmp (instToNumList (.Const n w)) r data.instrs_mem} s := by
  rintro ⟨⟨hw, hs⟩, hr, hv⟩
  have hinv := hw.2.2.2.2.2.2.2.1
  have hl := fun k => (lookup_insert_listCmp k (instToNumList (.Const n w)) r data.instrs_mem hinv).2
  refine ⟨Aux.M13PartF.WF_instrs _ _ r hw hr
      (lookup_insert_listCmp [] (instToNumList (.Const n w)) r data.instrs_mem hinv).1 hl ?_ ?_,
    Aux.M13PartF.SEM_instrs _ _ r hs hl ?_ ?_ ?_ ?_⟩
  · intro a h; simp [instToNumList] at h
  · intro op src h; simp [instToNumList, OpCurrHeapToNumList] at h
  · intro n' c h
    simp [instToNumList] at h
    rw [Aux.M13PartF.intToNum_inj h]; exact hv
  · intro a h; simp [instToNumList] at h
  · intro op src h; simp [instToNumList, OpCurrHeapToNumList] at h
  · intro l h; simp [instToNumList] at h
/- HOL4: ∀data s r a w. data_inv data s ∧ lookup r data.to_canonical = SOME r ∧ can_mem_arith a ∧ in_names_set a data.to_canonical ∧ get_var r s = SOME w ∧ evaluate (Inst (Arith a),s) = (NONE,set_var (firstRegOfArith a) w s) ⇒ data_inv (data with instrs_mem := insert listCmp (instToNumList (Arith a : inst)) r data.instrs_mem) s -/
theorem data_inv_insert_instrs_Arith {α C F : Type} (data : knowledge) (s : wordSem.state α C F) (r : Nat) (a : arith) (w : word_loc α) :
  data_inv data s ∧ sptree.lookup r data.to_canonical = some r ∧ can_mem_arith a ∧
    in_names_set a data.to_canonical ∧ get_var r s = some w ∧
    evaluate (.Inst (.Arith a), s) = (none, set_var (firstRegOfArith a) w s) →
      data_inv {data with instrs_mem := balanced_map.insert listCmp (instToNumList (.Arith a)) r data.instrs_mem} s := by
  rintro ⟨⟨hw, hs⟩, hr, hc, hn, hv, he⟩
  have hinv := hw.2.2.2.2.2.2.2.1
  have hl := fun k => (lookup_insert_listCmp k (instToNumList (.Arith a)) r data.instrs_mem hinv).2
  refine ⟨Aux.M13PartF.WF_instrs _ _ r hw hr
      (lookup_insert_listCmp [] (instToNumList (.Arith a)) r data.instrs_mem hinv).1 hl ?_ ?_,
    Aux.M13PartF.SEM_instrs _ _ r hs hl ?_ ?_ ?_ ?_⟩
  · intro a' h
    simp only [instToNumList, List.cons.injEq, true_and] at h
    have hk := arith_keys_eq (α := α) (C := C) (F := F) a a' ⟨hc, h.symm⟩
    refine ⟨?_, hk.1⟩
    unfold Aux.M13PartF.NAMES
    rw [hk.2.1]
    exact hn
  · intro op src h; simp [instToNumList, OpCurrHeapToNumList] at h
  · intro n' c h; simp [instToNumList] at h
  · intro a' h
    simp only [instToNumList, List.cons.injEq, true_and] at h
    exact ⟨w, hv, (arith_keys_eq a a' ⟨hc, h.symm⟩).2.2 s w he⟩
  · intro op src h; simp [instToNumList, OpCurrHeapToNumList] at h
  · intro l h; simp [instToNumList] at h
/- HOL4: ∀data s r op src w. data_inv data s ∧ lookup r data.to_canonical = SOME r ∧ lookup src data.to_canonical = SOME src ∧ word_exp s (Op op [Var src; Lookup CurrHeap]) = SOME w ∧ get_var r s = SOME w ⇒ data_inv (data with instrs_mem := insert listCmp (OpCurrHeapToNumList op src) r data.instrs_mem) s -/
theorem data_inv_insert_instrs_OpCurrHeap {α C F : Type} (data : knowledge) (s : wordSem.state α C F)
    (r src : Nat) (op : asm.binop) (w : word_loc α) :
  data_inv data s ∧ sptree.lookup r data.to_canonical = some r ∧ sptree.lookup src data.to_canonical = some src ∧
    word_exp s (.Op op [.Var src, .Lookup .CurrHeap]) = some w ∧ get_var r s = some w →
      data_inv {data with instrs_mem := balanced_map.insert listCmp (OpCurrHeapToNumList op src) r data.instrs_mem} s := by
  rintro ⟨⟨hw, hs⟩, hr, hsrc, he, hv⟩
  have hinv := hw.2.2.2.2.2.2.2.1
  have hl := fun k => (lookup_insert_listCmp k (OpCurrHeapToNumList op src) r data.instrs_mem hinv).2
  refine ⟨Aux.M13PartF.WF_instrs _ _ r hw hr
      (lookup_insert_listCmp [] (OpCurrHeapToNumList op src) r data.instrs_mem hinv).1 hl ?_ ?_,
    Aux.M13PartF.SEM_instrs _ _ r hs hl ?_ ?_ ?_ ?_⟩
  · intro a h; simp [instToNumList, OpCurrHeapToNumList] at h
  · intro op' src' h
    obtain ⟨rfl, rfl⟩ := Aux.M13PartF.heap_key h
    exact hsrc
  · intro n' c h; simp [instToNumList, OpCurrHeapToNumList] at h
  · intro a h; simp [instToNumList, OpCurrHeapToNumList] at h
  · intro op' src' h
    obtain ⟨rfl, rfl⟩ := Aux.M13PartF.heap_key h
    exact ⟨w, he, hv⟩
  · intro l h; simp [OpCurrHeapToNumList] at h
/- HOL4: ∀data s r l. data_inv data s ∧ lookup r data.to_canonical = SOME r ∧ lookup r s.locals = SOME (Loc l 0) ⇒ data_inv (data with instrs_mem := insert listCmp [48;l] r data.instrs_mem) s -/
theorem data_inv_insert_instrs_LocValue {α C F : Type} (data : knowledge) (s : wordSem.state α C F) (r l : Nat) :
  data_inv data s ∧ sptree.lookup r data.to_canonical = some r ∧ sptree.lookup r s.locals = some (.Loc l 0) →
    data_inv {data with instrs_mem := balanced_map.insert listCmp [48, l] r data.instrs_mem} s := by
  rintro ⟨⟨hw, hs⟩, hr, hv⟩
  have hinv := hw.2.2.2.2.2.2.2.1
  have hl := fun k => (lookup_insert_listCmp k [48, l] r data.instrs_mem hinv).2
  refine ⟨Aux.M13PartF.WF_instrs _ _ r hw hr
      (lookup_insert_listCmp [] [48, l] r data.instrs_mem hinv).1 hl ?_ ?_,
    Aux.M13PartF.SEM_instrs _ _ r hs hl ?_ ?_ ?_ ?_⟩
  · intro a h; simp [instToNumList] at h
  · intro op src h; simp [OpCurrHeapToNumList] at h
  · intro n' c h; simp [instToNumList] at h
  · intro a h; simp [instToNumList] at h
  · intro op src h; simp [OpCurrHeapToNumList] at h
  · intro l' h
    simp at h
    rw [h]; exact hv
/- HOL4: ∀data s r i p w data' p'. data_inv data s ∧ lookup r data.to_canonical = NONE ∧ add_to_data_aux data r i p = (data',p') ∧ evaluate (p,s) = (NONE,set_var r w s) ∧ (∀v. lookup listCmp i data.instrs_mem = SOME v ⇒ get_var v s = SOME w) ∧ (¬EVEN r ⇒ data_inv (data with to_canonical := insert r r data.to_canonical, instrs_mem := insert listCmp i r (data with to_canonical := insert r r data.to_canonical).instrs_mem) (set_var r w s)) ⇒ evaluate (p',s) = (NONE,set_var r w s) ∧ data_inv data' (set_var r w s) -/
theorem add_to_data_aux_correct {α C F : Type} (data : knowledge) (s : wordSem.state α C F) (r : Nat)
    (i : List Nat) (p : wordLang.prog) (w : word_loc α) (data' : knowledge) (p' : wordLang.prog) :
  data_inv data s ∧ sptree.lookup r data.to_canonical = none ∧ add_to_data_aux data r i p = (data', p') ∧
    evaluate (p, s) = (none, set_var r w s) ∧
    (∀ v, balanced_map.lookup listCmp i data.instrs_mem = some v → get_var v s = some w) ∧
    (¬ HOL.EVEN r → data_inv {{data with to_canonical := sptree.insert r r data.to_canonical} with
      instrs_mem := balanced_map.insert listCmp i r {data with to_canonical := sptree.insert r r data.to_canonical}.instrs_mem}
      (set_var r w s)) →
      evaluate (p', s) = (none, set_var r w s) ∧ data_inv data' (set_var r w s) := by
  rintro ⟨hd, hr, ha, he, hv, ho⟩
  have hd' : data_inv data (set_var r w s) := (data_inv_set_var data s r w hr).2 hd
  have hrs : get_var r (set_var r w s) = some w := by
    simp [get_var, set_var, Aux.lookup_insert_same]
  unfold add_to_data_aux at ha
  cases hl : balanced_map.lookup listCmp i data.instrs_mem with
  | some r' =>
    have hc : sptree.lookup r' data.to_canonical = some r' := hd.1.2.2.1 i r' hl
    have hk : get_var (lookup_any r' data.to_latest r') s = some w := by
      unfold lookup_any
      cases hla : sptree.lookup r' data.to_latest with
      | none => exact hv r' hl
      | some k => exact (hd.2.2.1 r' k hla).symm.trans (hv r' hl)
    have hne : r' ≠ r := by intro e; rw [e, hr] at hc; cases hc
    simp only [hl] at ha
    by_cases hev : HOL.EVEN r
    · simp only [if_pos hev, Prod.mk.injEq] at ha
      obtain ⟨rfl, rfl⟩ := ha
      exact ⟨evaluate_Move1 0 r _ w s hk, hd'⟩
    · simp only [if_neg hev, Prod.mk.injEq] at ha
      obtain ⟨rfl, rfl⟩ := ha
      refine ⟨evaluate_Move1 0 r _ w s hk, ?_⟩
      have heq : get_var r (set_var r w s) = get_var r' (set_var r w s) := by
        rw [hrs]
        have := hv r' hl
        simpa [get_var, set_var, Aux.lookup_insert, hne] using this.symm
      have hy : sptree.lookup r' (sptree.insert r r' data.to_canonical) = some r' := by
        rw [Aux.lookup_insert_ne _ _ _ _ hne]; exact hc
      have h1 := data_inv_insert_to_canonical data (set_var r w s) r r'
        ⟨hd', hr, hy, Aux.M13PartF.odd_of_not_even hev, (hd.1.1 r' r' hc).2.1, heq⟩
      exact data_inv_insert_to_latest _ (set_var r w s) r' r
        ⟨h1, (Aux.domain_iff _ _).2 ⟨r', hy⟩,
          (Aux.domain_iff _ _).2 ⟨r', Aux.lookup_insert_same _ _ _⟩, heq.symm⟩
  | none =>
    simp only [hl] at ha
    by_cases hev : HOL.EVEN r
    · simp only [if_pos hev, Prod.mk.injEq] at ha
      obtain ⟨rfl, rfl⟩ := ha
      exact ⟨he, hd'⟩
    · simp only [if_neg hev, Prod.mk.injEq] at ha
      obtain ⟨rfl, rfl⟩ := ha
      refine ⟨he, ?_⟩
      have hdom : sptree.domain (sptree.insert r r data.to_canonical) r :=
        (Aux.domain_iff _ _).2 ⟨r, Aux.lookup_insert_same _ _ _⟩
      exact data_inv_insert_to_latest _ (set_var r w s) r r ⟨ho hev, hdom, hdom, rfl⟩
/- HOL4: ∀data s x. data_inv data s ⇒ lookup (canonicalRegs data x) data.to_canonical = SOME (canonicalRegs data x) ∨ lookup (canonicalRegs data x) data.to_canonical = NONE -/
theorem canonicalRegs_self_or_fresh {α C F : Type} (data : knowledge) (s : wordSem.state α C F) (x : Nat) :
  data_inv data s → sptree.lookup (canonicalRegs data x) data.to_canonical = some (canonicalRegs data x) ∨
    sptree.lookup (canonicalRegs data x) data.to_canonical = none := by
  intro hdi
  unfold canonicalRegs lookup_any
  cases h : sptree.lookup x data.to_canonical with
  | none => simp [h]
  | some v =>
    have hv := hdi.1.1 x v h
    exact Or.inl hv.1
/- HOL4: ∀data s r1 x. data_inv data s ∧ lookup r1 data.to_canonical = NONE ⇒ lookup (canonicalRegs' r1 data x) data.to_canonical = SOME (canonicalRegs' r1 data x) ∨ lookup (canonicalRegs' r1 data x) data.to_canonical = NONE -/
theorem canonicalRegs'_self_or_fresh {α C F : Type} (data : knowledge) (s : wordSem.state α C F) (r1 x : Nat) :
  data_inv data s ∧ sptree.lookup r1 data.to_canonical = none →
    sptree.lookup (canonicalRegs' r1 data x) data.to_canonical = some (canonicalRegs' r1 data x) ∨
      sptree.lookup (canonicalRegs' r1 data x) data.to_canonical = none := by
  rintro ⟨hdi, hr1⟩
  unfold canonicalRegs' canonicalRegs lookup_any
  cases h : sptree.lookup x data.to_canonical with
  | none => simp [h]
  | some v =>
    have hv := hdi.1.1 x v h
    by_cases he : v = r1
    · have hvr : sptree.lookup r1 data.to_canonical = some r1 := by simpa [he] using hv.1
      rw [hvr] at hr1
      cases hr1
    · simp [h, he, hv.1]
/- HOL4: ∀a. can_mem_arith a ⇒ EVERY ODD (arithReads a) -/
theorem can_mem_arith_ODD_reads (a : arith) : can_mem_arith a → HOL.EVERY HOL.ODD (arithReads a) := by
  cases a with
  | Binop op r1 r2 ri => cases ri <;> simp [can_mem_arith, arithReads, HOL.EVERY]
  | Shift sh r1 r2 ri => cases ri <;> simp [can_mem_arith, arithReads, HOL.EVERY]
  | Div r1 r2 r3 => simp [can_mem_arith, arithReads, HOL.EVERY]
  | LongMul r1 r2 r3 r4 => simp [can_mem_arith, arithReads, HOL.EVERY]
  | LongDiv r1 r2 r3 r4 r5 => simp [can_mem_arith, arithReads, HOL.EVERY]
  | AddCarry r1 r2 r3 r4 => simp [can_mem_arith, arithReads, HOL.EVERY]
  | AddOverflow r1 r2 r3 r4 => simp [can_mem_arith, arithReads, HOL.EVERY]
  | SubOverflow r1 r2 r3 r4 => simp [can_mem_arith, arithReads, HOL.EVERY]
  | IMul r1 r2 r3 r4 => simp [can_mem_arith, arithReads, HOL.EVERY]
  | IDiv r1 r2 r3 r4 => simp [can_mem_arith, arithReads, HOL.EVERY]
/- HOL4: ∀data s r w data' p'. data_inv data s ∧ lookup r data.to_canonical = NONE ∧ ¬EVEN r ∧ add_to_data_const data r w = (data',p') ⇒ evaluate (p',s) = (NONE,set_var r (Word (i2w w)) s) ∧ data_inv data' (set_var r (Word (i2w w)) s) -/
theorem add_to_data_const_correct {α C F : Type} (data : knowledge) (s : wordSem.state α C F)
    (r : Nat) (w : Int) (data' : knowledge) (p' : wordLang.prog) :
  data_inv data s ∧ sptree.lookup r data.to_canonical = none ∧ ¬ HOL.EVEN r ∧
    add_to_data_const data r w = (data', p') →
      evaluate (p', s) = (none, set_var r (.Word (HOL.i2w w)) s) ∧
        data_inv data' (set_var r (.Word (HOL.i2w w)) s) := by
  rintro ⟨hd, hr, hev, ha⟩
  have hd' : data_inv data (set_var r (.Word (HOL.i2w w)) s) := (data_inv_set_var data s r _ hr).2 hd
  have hrs : get_var r (set_var r (.Word (HOL.i2w w)) s) = some (.Word (HOL.i2w w)) := by
    simp [get_var, set_var, Aux.lookup_insert_same]
  have hodd := Aux.M13PartF.odd_of_not_even hev
  have he : evaluate (.Inst (.Const r w), s) = (none, set_var r (.Word (HOL.i2w w)) s) := by
    simp [evaluate, wordSem.inst, assign, word_exp]
  unfold add_to_data_const at ha
  cases hl : balanced_map.lookup listCmp (instToNumList (.Const r w)) data.instrs_mem with
  | some r' =>
    have hc : sptree.lookup r' data.to_canonical = some r' := hd.1.2.2.1 _ r' hl
    have hne : r' ≠ r := by intro e; rw [e, hr] at hc; cases hc
    simp only [hl, Prod.mk.injEq] at ha
    obtain ⟨rfl, rfl⟩ := ha
    refine ⟨he, ?_⟩
    have heq : get_var r (set_var r (.Word (HOL.i2w w)) s) = get_var r' (set_var r (.Word (HOL.i2w w)) s) := by
      rw [hrs]
      have := hd'.2.2.2.1 r w r' hl
      exact this.symm
    have hy : sptree.lookup r' (sptree.insert r r' data.to_canonical) = some r' := by
      rw [Aux.lookup_insert_ne _ _ _ _ hne]; exact hc
    have h1 := data_inv_insert_to_canonical data _ r r'
      ⟨hd', hr, hy, hodd, (hd.1.1 r' r' hc).2.1, heq⟩
    exact data_inv_insert_to_latest _ _ r' r
      ⟨h1, (Aux.domain_iff _ _).2 ⟨r', hy⟩,
        (Aux.domain_iff _ _).2 ⟨r', Aux.lookup_insert_same _ _ _⟩, heq.symm⟩
  | none =>
    simp only [hl, Prod.mk.injEq] at ha
    obtain ⟨rfl, rfl⟩ := ha
    refine ⟨he, ?_⟩
    have hdom : sptree.domain (sptree.insert r r data.to_canonical) r :=
      (Aux.domain_iff _ _).2 ⟨r, Aux.lookup_insert_same _ _ _⟩
    have h1 := data_inv_insert_to_canonical data _ r r
      ⟨hd', hr, Aux.lookup_insert_same _ _ _, hodd, hodd, rfl⟩
    have h2 := data_inv_insert_instrs_Const _ _ r r w ⟨h1, Aux.lookup_insert_same _ _ _, hrs⟩
    exact data_inv_insert_to_latest _ _ r r ⟨h2, hdom, hdom, rfl⟩
/- HOL4: ∀data s r l data' p'. data_inv data s ∧ lookup r data.to_canonical = NONE ∧ l ∈ domain s.code ∧ add_to_data_aux data r [48;l] (LocValue r l) = (data',p') ⇒ evaluate (p',s) = (NONE,set_var r (Loc l 0) s) ∧ data_inv data' (set_var r (Loc l 0) s) -/
theorem add_to_data_LocValue_correct {α C F : Type} (data : knowledge) (s : wordSem.state α C F)
    (r l : Nat) (data' : knowledge) (p' : wordLang.prog) :
  data_inv data s ∧ sptree.lookup r data.to_canonical = none ∧ sptree.domain s.code l ∧
    add_to_data_aux data r [48, l] (.LocValue r l) = (data', p') →
      evaluate (p', s) = (none, set_var r (.Loc l 0) s) ∧ data_inv data' (set_var r (.Loc l 0) s) := by
  rintro ⟨hd, hr, hcode, ha⟩
  have hd' : data_inv data (set_var r (.Loc l 0) s) := (data_inv_set_var data s r _ hr).2 hd
  have hrs : get_var r (set_var r (.Loc l 0) s) = some (.Loc l 0) := by
    simp [get_var, set_var, Aux.lookup_insert_same]
  refine add_to_data_aux_correct data s r _ _ _ data' p' ⟨hd, hr, ha, ?_, ?_, ?_⟩
  · simp [evaluate, hcode]
  · intro v hv
    exact hd.2.2.2.2.2.2.1 l v hv
  · intro hev
    have hodd := Aux.M13PartF.odd_of_not_even hev
    have h1 := data_inv_insert_to_canonical data _ r r
      ⟨hd', hr, Aux.lookup_insert_same _ _ _, hodd, hodd, rfl⟩
    exact data_inv_insert_instrs_LocValue _ _ r l ⟨h1, Aux.lookup_insert_same _ _ _, hrs⟩
/- HOL4: ∀data s b r1 r2 r2' w data' p'. data_inv data s ∧ lookup r1 data.to_canonical = NONE ∧ r2' = canonicalRegs' r1 data r2 ∧ ¬EVEN r2 ∧ r2 ≠ r1 ∧ word_exp s (Op b [Var r2; Lookup CurrHeap]) = SOME w ∧ add_to_data_aux (register_read data r2') r1 (OpCurrHeapToNumList b r2') (OpCurrHeap b r1 r2) = (data',p') ⇒ evaluate (p',s) = (NONE,set_var r1 w s) ∧ data_inv data' (set_var r1 w s) -/
theorem add_to_data_OpCurrHeap_correct {α C F : Type} (data : knowledge) (s : wordSem.state α C F)
    (b : asm.binop) (r1 r2 r2' : Nat) (w : word_loc α) (data' : knowledge) (p' : wordLang.prog) :
  data_inv data s ∧ sptree.lookup r1 data.to_canonical = none ∧ r2' = canonicalRegs' r1 data r2 ∧
    ¬ HOL.EVEN r2 ∧ r2 ≠ r1 ∧ word_exp s (.Op b [.Var r2, .Lookup .CurrHeap]) = some w ∧
    add_to_data_aux (register_read data r2') r1 (OpCurrHeapToNumList b r2') (.OpCurrHeap b r1 r2) = (data', p') →
      evaluate (p', s) = (none, set_var r1 w s) ∧ data_inv data' (set_var r1 w s) := by
  rintro ⟨hd, hr, rfl, hev2, hne, he, ha⟩
  have hget := canonicalRegs'_correct r1 data r2 s hd
  have hself := (Aux.M13PartF.canon'_sf hd.1 r1 r2 hr).symm
  have hn1 : canonicalRegs' r1 data r2 ≠ r1 := Aux.M13PartF.canon'_ne hne
  have hev' : ¬ HOL.EVEN (canonicalRegs' r1 data r2) := Aux.M13PartF.canon'_not_even hd.1 hev2
  generalize canonicalRegs' r1 data r2 = q at *
  have hd1 := data_inv_register_read data s q hd
  have hr1 : sptree.lookup r1 (register_read data q).to_canonical = none := by
    rw [lookup_register_read, if_neg (fun h => hn1 h.1.symm)]; exact hr
  have hq : sptree.lookup q (register_read data q).to_canonical = some q := by
    rw [lookup_register_read]
    rcases hself with h | h
    · rw [if_neg (fun h' => by rw [h'.2.2] at h; cases h)]; exact h
    · rw [if_pos ⟨rfl, hev', h⟩]
  have he' : word_exp s (.Op b [.Var q, .Lookup .CurrHeap]) = some w := by
    simpa [word_exp, hget] using he
  refine add_to_data_aux_correct _ s r1 _ _ w data' p' ⟨hd1, hr1, ha, ?_, ?_, ?_⟩
  · simp only [evaluate, he]
  · intro v hv
    obtain ⟨w', h1, h2⟩ := hd1.2.2.2.2.2.1 b q v hv
    rw [he'] at h1
    rw [h2, h1]
  · intro hev
    have hodd := Aux.M13PartF.odd_of_not_even hev
    have hd' := (data_inv_set_var _ s r1 w hr1).2 hd1
    have h1 := data_inv_insert_to_canonical _ _ r1 r1
      ⟨hd', hr1, Aux.lookup_insert_same _ _ _, hodd, hodd, rfl⟩
    refine data_inv_insert_instrs_OpCurrHeap _ _ r1 q b w ⟨h1, Aux.lookup_insert_same _ _ _, ?_, ?_, ?_⟩
    · dsimp only
      rw [Aux.lookup_insert_ne _ _ _ _ hn1]; exact hq
    · simpa [word_exp, get_var, get_store, set_var, Aux.lookup_insert, hn1] using he'
    · simp [get_var, set_var, Aux.lookup_insert_same]
/- HOL4: ∀data s a a' r w data' p'. data_inv data s ∧ lookup r data.to_canonical = NONE ∧ a' = canonicalArith data a ∧ can_mem_arith a' ∧ ¬MEM r (arithReads a') ∧ r = firstRegOfArith a ∧ evaluate (Inst (Arith a),s) = (NONE,set_var r w s) ∧ add_to_data (register_reads data (arithReads a')) r (Arith a' : inst) (Arith a) = (data',p') ⇒ evaluate (p',s) = (NONE,set_var r w s) ∧ data_inv data' (set_var r w s) -/
theorem add_to_data_Arith_correct {α C F : Type} (data : knowledge) (s : wordSem.state α C F)
    (a a' : arith) (r : Nat) (w : word_loc α) (data' : knowledge) (p' : wordLang.prog) :
  data_inv data s ∧ sptree.lookup r data.to_canonical = none ∧ a' = canonicalArith data a ∧
    can_mem_arith a' ∧ ¬ r ∈ arithReads a' ∧ r = firstRegOfArith a ∧
    evaluate (.Inst (.Arith a), s) = (none, set_var r w s) ∧
    add_to_data (register_reads data (arithReads a')) r (.Arith a') (.Arith a) = (data', p') →
      evaluate (p', s) = (none, set_var r w s) ∧ data_inv data' (set_var r w s) := by
  rintro ⟨hd, hr, ha', hcm, hnr, hfr, he, ha⟩
  have hf' : firstRegOfArith a' = r := by rw [ha', firstRegOfArith_canonicalArith, hfr]
  have he' : evaluate (.Inst (.Arith a'), s) = (none, set_var r w s) := by
    simp only [evaluate] at he ⊢
    rw [ha', canonicalArith_correct data s a hd]; exact he
  have hnames : in_names_set a' (register_reads data (arithReads a')).to_canonical := by
    have hself := Aux.M13PartF.arith_reads_sf hd.1 a (ha' ▸ hcm) (hfr.symm ▸ hr)
    rw [← ha', Aux.EVERY_iff] at hself
    unfold in_names_set
    rw [Aux.EVERY_iff]
    intro x hx
    rw [lookup_register_reads]
    rcases hself x hx with h | h
    · rw [if_pos ⟨hx, Aux.M13PartF.arith_reads_not_even hcm hx, h⟩]
    · rw [if_neg (fun h' => by rw [h'.2.2] at h; cases h)]; exact h
  have hd1 := data_inv_register_reads (arithReads a') data s hd
  have hr1 : sptree.lookup r (register_reads data (arithReads a')).to_canonical = none := by
    rw [lookup_register_reads, if_neg (fun h => hnr h.1)]; exact hr
  unfold add_to_data at ha
  refine add_to_data_aux_correct _ s r _ _ w data' p' ⟨hd1, hr1, ha, he, ?_, ?_⟩
  · intro v hv
    obtain ⟨w', h1, h2⟩ := hd1.2.2.2.2.1 a' v hv
    rw [he', hf'] at h2
    rw [h1, Aux.M13PartF.set_var_inj (Prod.mk.inj h2).2]
  · intro hev
    have hodd := Aux.M13PartF.odd_of_not_even hev
    have hd' := (data_inv_set_var _ s r w hr1).2 hd1
    have h1 := data_inv_insert_to_canonical _ _ r r
      ⟨hd', hr1, Aux.lookup_insert_same _ _ _, hodd, hodd, rfl⟩
    refine data_inv_insert_instrs_Arith _ _ r a' w ⟨h1, Aux.lookup_insert_same _ _ _, hcm,
      Aux.M13PartF.NAMES_mono (tc := (register_reads data (arithReads a')).to_canonical) (fun v hv => by
        dsimp only
        rw [Aux.lookup_insert, if_neg (fun e => by rw [e, hr1] at hv; cases hv)]
        exact hv) hnames, ?_, ?_⟩
    · simp [get_var, set_var, Aux.lookup_insert_same]
    · exact (evaluate_arith_set_var a' r w w s ⟨hcm, hnr⟩).2 (by rw [hf']; exact he')
/- HOL4: ∀data s r op a ofs w. data_inv data s ∧ lookup r data.to_canonical = SOME r ∧ lookup a data.to_canonical = SOME a ∧ ¬is_store op ∧ get_var r s = SOME w ∧ (∀r'. evaluate (Inst (Mem op r' (Addr a ofs)),s) = (NONE,set_var r' w s)) ⇒ data_inv (data with loads_mem := insert listCmp (loadToNumList op a ofs) r data.loads_mem) s -/
theorem data_inv_insert_loads {α C F : Type} (data : knowledge) (s : wordSem.state α C F)
    (r a : Nat) (op : memop) (ofs : Int) (w : word_loc α) :
  data_inv data s ∧ sptree.lookup r data.to_canonical = some r ∧ sptree.lookup a data.to_canonical = some a ∧
    ¬ is_store op ∧ get_var r s = some w ∧
    (∀ r', evaluate (.Inst (.Mem op r' (.Addr a ofs)), s) = (none, set_var r' w s)) →
      data_inv {data with loads_mem := balanced_map.insert listCmp (loadToNumList op a ofs) r data.loads_mem} s := by
  rintro ⟨⟨hw, hs⟩, hr, ha, _, hv, he⟩
  have hinv := hw.2.2.2.2.2.2.2.2.2.2
  have hl := fun k => (lookup_insert_listCmp k (loadToNumList op a ofs) r data.loads_mem hinv).2
  refine ⟨Aux.M13PartF.WF_loads _ _ r hw hr
      (lookup_insert_listCmp [] (loadToNumList op a ofs) r data.loads_mem hinv).1 hl ?_,
    Aux.M13PartF.SEM_loads _ _ r hs hl ?_⟩
  · intro op' a' ofs' h
    obtain ⟨rfl, rfl, rfl⟩ := Aux.M13PartF.load_key h
    exact ha
  · intro op' a' ofs' _ h
    obtain ⟨rfl, rfl, rfl⟩ := Aux.M13PartF.load_key h
    exact ⟨w, hv, he⟩
/- HOL4: ∀data s r i p w data' p'. data_inv data s ∧ lookup r data.to_canonical = NONE ∧ add_to_load_aux data r i p = (data',p') ∧ evaluate (p,s) = (NONE,set_var r w s) ∧ (∀v. lookup listCmp i data.loads_mem = SOME v ⇒ get_var v s = SOME w) ∧ (¬EVEN r ⇒ data_inv (data with to_canonical := insert r r data.to_canonical, loads_mem := insert listCmp i r (data with to_canonical := insert r r data.to_canonical).loads_mem) (set_var r w s)) ⇒ evaluate (p',s) = (NONE,set_var r w s) ∧ data_inv data' (set_var r w s) -/
theorem add_to_load_aux_correct {α C F : Type} (data : knowledge) (s : wordSem.state α C F) (r : Nat)
    (i : List Nat) (p : wordLang.prog) (w : word_loc α) (data' : knowledge) (p' : wordLang.prog) :
  data_inv data s ∧ sptree.lookup r data.to_canonical = none ∧ add_to_load_aux data r i p = (data', p') ∧
    evaluate (p, s) = (none, set_var r w s) ∧
    (∀ v, balanced_map.lookup listCmp i data.loads_mem = some v → get_var v s = some w) ∧
    (¬ HOL.EVEN r → data_inv {{data with to_canonical := sptree.insert r r data.to_canonical} with
      loads_mem := balanced_map.insert listCmp i r {data with to_canonical := sptree.insert r r data.to_canonical}.loads_mem}
      (set_var r w s)) → evaluate (p', s) = (none, set_var r w s) ∧ data_inv data' (set_var r w s) := by
  rintro ⟨hd, hr, ha, he, hv, ho⟩
  have hd' : data_inv data (set_var r w s) := (data_inv_set_var data s r w hr).2 hd
  have hrs : get_var r (set_var r w s) = some w := by
    simp [get_var, set_var, Aux.lookup_insert_same]
  unfold add_to_load_aux at ha
  cases hl : balanced_map.lookup listCmp i data.loads_mem with
  | some r' =>
    have hc : sptree.lookup r' data.to_canonical = some r' := hd.1.2.2.2.2.2.2.2.2.1 i r' hl
    have hk : get_var (lookup_any r' data.to_latest r') s = some w := by
      unfold lookup_any
      cases hla : sptree.lookup r' data.to_latest with
      | none => exact hv r' hl
      | some k => exact (hd.2.2.1 r' k hla).symm.trans (hv r' hl)
    have hne : r' ≠ r := by intro e; rw [e, hr] at hc; cases hc
    simp only [hl] at ha
    by_cases hev : HOL.EVEN r
    · simp only [if_pos hev, Prod.mk.injEq] at ha
      obtain ⟨rfl, rfl⟩ := ha
      exact ⟨evaluate_Move1 0 r _ w s hk, hd'⟩
    · simp only [if_neg hev, Prod.mk.injEq] at ha
      obtain ⟨rfl, rfl⟩ := ha
      refine ⟨evaluate_Move1 0 r _ w s hk, ?_⟩
      have heq : get_var r (set_var r w s) = get_var r' (set_var r w s) := by
        rw [hrs]
        have := hv r' hl
        simpa [get_var, set_var, Aux.lookup_insert, hne] using this.symm
      have hy : sptree.lookup r' (sptree.insert r r' data.to_canonical) = some r' := by
        rw [Aux.lookup_insert_ne _ _ _ _ hne]; exact hc
      have h1 := data_inv_insert_to_canonical data (set_var r w s) r r'
        ⟨hd', hr, hy, Aux.M13PartF.odd_of_not_even hev, (hd.1.1 r' r' hc).2.1, heq⟩
      exact data_inv_insert_to_latest _ (set_var r w s) r' r
        ⟨h1, (Aux.domain_iff _ _).2 ⟨r', hy⟩,
          (Aux.domain_iff _ _).2 ⟨r', Aux.lookup_insert_same _ _ _⟩, heq.symm⟩
  | none =>
    simp only [hl] at ha
    by_cases hev : HOL.EVEN r
    · simp only [if_pos hev, Prod.mk.injEq] at ha
      obtain ⟨rfl, rfl⟩ := ha
      exact ⟨he, hd'⟩
    · simp only [if_neg hev, Prod.mk.injEq] at ha
      obtain ⟨rfl, rfl⟩ := ha
      refine ⟨he, ?_⟩
      have hdom : sptree.domain (sptree.insert r r data.to_canonical) r :=
        (Aux.domain_iff _ _).2 ⟨r, Aux.lookup_insert_same _ _ _⟩
      exact data_inv_insert_to_latest _ (set_var r w s) r r ⟨ho hev, hdom, hdom, rfl⟩
/- HOL4: ∀data s op r a a' ofs w data' p'. data_inv data s ∧ lookup r data.to_canonical = NONE ∧ a' = canonicalRegs' r data a ∧ ¬is_store op ∧ ¬EVEN r ∧ ¬EVEN a ∧ a ≠ r ∧ evaluate (Inst (Mem op r (Addr a ofs)),s) = (NONE,set_var r w s) ∧ add_to_load_aux (register_read data a') r (loadToNumList op a' ofs) (Inst (Mem op r (Addr a ofs))) = (data',p') ⇒ evaluate (p',s) = (NONE,set_var r w s) ∧ data_inv data' (set_var r w s) -/
theorem add_to_load_correct {α C F : Type} (data : knowledge) (s : wordSem.state α C F) (op : memop)
    (r a a' : Nat) (ofs : Int) (w : word_loc α) (data' : knowledge) (p' : wordLang.prog) :
  data_inv data s ∧ sptree.lookup r data.to_canonical = none ∧ a' = canonicalRegs' r data a ∧
    ¬ is_store op ∧ ¬ HOL.EVEN r ∧ ¬ HOL.EVEN a ∧ a ≠ r ∧
    evaluate (.Inst (.Mem op r (.Addr a ofs)), s) = (none, set_var r w s) ∧
    add_to_load_aux (register_read data a') r (loadToNumList op a' ofs) (.Inst (.Mem op r (.Addr a ofs))) = (data', p') →
      evaluate (p', s) = (none, set_var r w s) ∧ data_inv data' (set_var r w s) := by
  rintro ⟨hd, hr, rfl, hst, hev, heva, hne, he, ha⟩
  have hget := canonicalRegs'_correct r data a s hd
  have hself := (Aux.M13PartF.canon'_sf hd.1 r a hr).symm
  have hn1 : canonicalRegs' r data a ≠ r := Aux.M13PartF.canon'_ne hne
  have hev' : ¬ HOL.EVEN (canonicalRegs' r data a) := Aux.M13PartF.canon'_not_even hd.1 heva
  generalize canonicalRegs' r data a = q at *
  have hd1 := data_inv_register_read data s q hd
  have hr1 : sptree.lookup r (register_read data q).to_canonical = none := by
    rw [lookup_register_read, if_neg (fun h => hn1 h.1.symm)]; exact hr
  have hq : sptree.lookup q (register_read data q).to_canonical = some q := by
    rw [lookup_register_read]
    rcases hself with h | h
    · rw [if_neg (fun h' => by rw [h'.2.2] at h; cases h)]; exact h
    · rw [if_pos ⟨rfl, hev', h⟩]
  have he' : ∀ r', evaluate (.Inst (.Mem op r' (.Addr q ofs)), s) = (none, set_var r' w s) := fun r' =>
    evaluate_load_any_dest op r q r' ofs w s
      ⟨hst, evaluate_load_change_addr op r a q ofs w s ⟨hst, hget, he⟩⟩
  refine add_to_load_aux_correct _ s r _ _ w data' p' ⟨hd1, hr1, ha, he, ?_, ?_⟩
  · intro v hv
    obtain ⟨w', h1, h2⟩ := hd1.2.2.2.2.2.2.2.2 op q ofs v hst hv
    have h3 := h2 r
    rw [he' r] at h3
    rw [h1, Aux.M13PartF.set_var_inj (Prod.mk.inj h3).2]
  · intro hev
    have hodd := Aux.M13PartF.odd_of_not_even hev
    have hd' := (data_inv_set_var _ s r w hr1).2 hd1
    have h1 := data_inv_insert_to_canonical _ _ r r
      ⟨hd', hr1, Aux.lookup_insert_same _ _ _, hodd, hodd, rfl⟩
    refine data_inv_insert_loads _ _ r q op ofs w ⟨h1, Aux.lookup_insert_same _ _ _, ?_, hst, ?_, ?_⟩
    · dsimp only
      rw [Aux.lookup_insert_ne _ _ _ _ hn1]; exact hq
    · simp [get_var, set_var, Aux.lookup_insert_same]
    · intro r'
      exact (evaluate_load_set_var op r' q r ofs w w s ⟨hst, hn1⟩).2 (he' r')
/- HOL4: ∀moves. MAP FST (MAP (λ(a,b). (a,canonicalRegs data b)) moves) = MAP FST moves -/
theorem MAP_FST_lemma {α : Type} (moves : List (α × Nat)) (data : knowledge) :
  List.map Prod.fst (List.map (fun p => (p.1, canonicalRegs data p.2)) moves) = List.map Prod.fst moves := by
  induction moves <;> simp [*]
/- HOL4: ∀moves x. get_vars (MAP SND moves) s = SOME x ∧ data_inv data s ⇒ get_vars (MAP SND (MAP (λ(a,b). (a,canonicalRegs data b)) moves)) s = SOME x -/
theorem MAP_SND_lemma {α C F β : Type} (moves : List (β × Nat)) (x : List (word_loc α))
    (data : knowledge) (s : wordSem.state α C F) :
  get_vars (List.map Prod.snd moves) s = some x ∧ data_inv data s →
    get_vars (List.map Prod.snd (List.map (fun p => (p.1, canonicalRegs data p.2)) moves)) s = some x := by
  intro h
  induction moves generalizing x with
  | nil => simpa using h.1
  | cons p moves ih =>
    simp only [List.map_cons, get_vars] at h ⊢
    cases hg : get_var p.2 s with
    | none => simp [hg] at h
    | some w =>
      cases ht : get_vars (List.map Prod.snd moves) s with
      | none => simp [hg, ht] at h
      | some ws =>
        have hw : get_var (canonicalRegs data p.2) s = some w := by
          rw [canonicalRegs_correct data p.2 s h.2]
          exact hg
        have hi := ih (x := ws) ⟨ht, h.2⟩
        have heq : w :: ws = x := by
          apply Option.some.inj
          simpa [hg, ht] using h.1
        have hi' : get_vars (List.map (fun q => canonicalRegs data q.2) moves) s = some ws := by
          simpa [List.map_map, Function.comp_def] using hi
        rw [hw]
        simpa [List.map_map, Function.comp_def, hi', heq]
/- HOL4: ∀xs r. lookup r (map_insert xs m) = case ALOOKUP xs r of NONE => lookup r m | SOME r' => SOME r' -/
theorem lookup_map_insert0 {α : Type} (xs : List (Nat × α)) (r : Nat) (m : HOL.num_map α) :
  sptree.lookup r (map_insert xs m) =
    match HOL.ALOOKUP xs r with | none => sptree.lookup r m | some r' => some r' := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    simp only [map_insert, HOL.ALOOKUP]
    rw [Aux.lookup_insert]
    by_cases h : r = p.1
    · simp [h]
    · rw [if_neg h, ih]
      simp [Ne.symm h]
/- HOL4: ∀xs xs' x y s. ¬MEM x xs ∧ ¬MEM y xs ⇒ get_var x s = get_var y s ⇒ get_var x (set_vars xs xs' s) = get_var y (set_vars xs xs' s) -/
theorem get_set_vars_lemma {α C F : Type} (xs : List Nat) (xs' : List (word_loc α)) (x y : Nat) (s : wordSem.state α C F) :
  ¬ x ∈ xs ∧ ¬ y ∈ xs → get_var x s = get_var y s →
    get_var x (set_vars xs xs' s) = get_var y (set_vars xs xs' s) := by
  induction xs generalizing xs' x y with
  | nil =>
    rintro ⟨hxn, hyn⟩ heq
    simpa [set_vars, sptree.alist_insert] using heq
  | cons a xs ih =>
    rintro ⟨hxn, hyn⟩ heq
    cases xs' with
    | nil => simpa [set_vars, sptree.alist_insert] using heq
    | cons v xs' =>
      simp only [set_vars, sptree.alist_insert, get_var, Aux.lookup_insert]
      have hx : x ≠ a := by intro h; exact hxn (by simp [h])
      have hy : y ≠ a := by intro h; exact hyn (by simp [h])
      simp [hx, hy]
      apply ih (xs' := xs') (x := x) (y := y)
      · exact ⟨(by intro h; exact hxn (by simp [h])), (by intro h; exact hyn (by simp [h]))⟩
      · exact heq
/- HOL4: ∀rs vs r s. ¬MEM r rs ⇒ get_var r (set_vars rs vs s) = get_var r s -/
theorem get_set_vars_not_in {α C F : Type} (rs : List Nat) (vs : List (word_loc α)) (r : Nat) (s : wordSem.state α C F) :
  ¬ r ∈ rs → get_var r (set_vars rs vs s) = get_var r s := by
  induction rs generalizing vs with
  | nil => intro hr; rfl
  | cons a rs ih =>
    intro hr
    cases vs with
    | nil => simp [set_vars, sptree.alist_insert]
    | cons v vs =>
      simp only [set_vars, sptree.alist_insert, get_var, Aux.lookup_insert]
      have hne : r ≠ a := by intro h; exact hr (by simp [h])
      simp [hne]
      apply ih (vs := vs)
      intro hmem
      exact hr (by simp [hmem])
/- HOL4: ∀moves r p_2. MEM (r,p_2) moves ⇒ MEM r (MAP FST moves) -/
theorem MEM_FST_reduc {α β : Type} (moves : List (α × β)) (r : α) (p₂ : β) :
  (r, p₂) ∈ moves → r ∈ List.map Prod.fst moves := by
  intro h
  induction moves with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.map_cons, List.mem_cons] at h ⊢
    rcases h with h | h
    · exact Or.inl (congrArg Prod.fst h)
    · exact Or.inr (ih h)
/- HOL4: ∀moves r p_2 x s. MEM (r,p_2) moves ⇒ ALL_DISTINCT (MAP FST moves) ⇒ get_vars (MAP SND moves) s = SOME x ⇒ get_var r (set_vars (MAP FST moves) x s) = get_var p_2 s -/
theorem get_set_vars_in {α C F : Type} (moves : List (Nat × Nat)) (r p₂ : Nat) (x : List (word_loc α)) (s : wordSem.state α C F) :
  (r, p₂) ∈ moves → HOL.ALL_DISTINCT (List.map Prod.fst moves) →
    get_vars (List.map Prod.snd moves) s = some x →
      get_var r (set_vars (List.map Prod.fst moves) x s) = get_var p₂ s :=
  fun hm hd hg => Aux.M13PartF.get_set_vars_mem moves r p₂ x s s hm hd hg
/- HOL4: ∀moves r p_2 x' x data s. MEM (r,p_2) moves ⇒ ALL_DISTINCT (MAP FST moves) ⇒ lookup p_2 data.to_canonical = SOME x' ⇒ get_vars (MAP SND (MAP (λ(a,b). (a,canonicalRegs data b)) moves)) s = SOME x ⇒ get_var r (set_vars (MAP FST moves) x s) = get_var x' s -/
theorem get_set_vars_in_2 {α C F : Type} (moves : List (Nat × Nat)) (r p₂ x' : Nat) (x : List (word_loc α))
    (data : knowledge) (s : wordSem.state α C F) :
  (r, p₂) ∈ moves → HOL.ALL_DISTINCT (List.map Prod.fst moves) →
    sptree.lookup p₂ data.to_canonical = some x' →
      get_vars (List.map Prod.snd (List.map (fun p => (p.1, canonicalRegs data p.2)) moves)) s = some x →
        get_var r (set_vars (List.map Prod.fst moves) x s) = get_var x' s := by
  intro hm hd hl hg
  have hx : canonicalRegs data p₂ = x' := by simp [canonicalRegs, lookup_any, hl]
  have h := Aux.M13PartF.get_set_vars_mem (List.map (fun p => (p.1, canonicalRegs data p.2)) moves)
    r x' x s s (List.mem_map.2 ⟨_, hm, by simp [hx]⟩) (by rw [MAP_FST_lemma]; exact hd) hg
  rwa [MAP_FST_lemma] at h
/- HOL4: ∀moves v data c x. ¬MEM v (MAP FST moves) ⇒ lookup v s.locals = SOME (Word c) ⇒ lookup v (set_vars (MAP FST moves) x s).locals = SOME (Word c) -/
theorem lookup_set_vars_not_in {α C F β δ : Type} (moves : List (Nat × β)) (v : Nat) (data : δ)
    (c : HOL.word α) (x : List (word_loc α)) (s : wordSem.state α C F) :
  ¬ v ∈ (moves.map Prod.fst) → sptree.lookup v s.locals = some (.Word c) →
    sptree.lookup v (set_vars (moves.map Prod.fst) x s).locals = some (.Word c) := by
  intro hm hv
  have hget : get_var v (set_vars (moves.map Prod.fst) x s) = get_var v s :=
    get_set_vars_not_in (moves.map Prod.fst) x v s hm
  change get_var v (set_vars (moves.map Prod.fst) x s) = some (.Word c)
  change get_var v s = some (.Word c) at hv
  rw [hget, hv]
/- HOL4: ∀l n an. list_insert l (insert n () an) = insert n () (list_insert l an) -/
theorem list_insert_insert (l : List Nat) (n : Nat) (an : HOL.num_set) :
  sptree.list_insert l (sptree.insert n () an) = sptree.insert n () (sptree.list_insert l an) :=
  Aux.M13PartF.list_insert_comm l n an
/- HOL4: ∀data s x y tc tl. data_inv (data with <|to_canonical := tc; to_latest := tl|>) s ∧ lookup x tc = NONE ∧ lookup y (insert x y tc) = SOME y ∧ ODD x ∧ ODD y ∧ get_var x s = get_var y s ⇒ data_inv (data with <|to_canonical := insert x y tc; to_latest := tl|>) s -/
theorem data_inv_insert_canonical_pair {α C F : Type} (data : knowledge) (s : wordSem.state α C F)
    (x y : Nat) (tc tl : HOL.num_map Nat) :
  data_inv {data with to_canonical := tc, to_latest := tl} s ∧ sptree.lookup x tc = none ∧
    sptree.lookup y (sptree.insert x y tc) = some y ∧ HOL.ODD x ∧ HOL.ODD y ∧ get_var x s = get_var y s →
      data_inv {data with to_canonical := sptree.insert x y tc, to_latest := tl} s := by
  exact data_inv_insert_to_canonical {data with to_canonical := tc, to_latest := tl} s x y
/- HOL4: ∀data s x y tc tl. data_inv (data with <|to_canonical := tc; to_latest := tl|>) s ∧ lookup x tc = NONE ∧ lookup y tc = SOME y ∧ ODD x ∧ ODD y ∧ get_var x s = get_var y s ⇒ data_inv (data with <|to_canonical := insert x y tc; to_latest := insert y x tl|>) s -/
theorem data_inv_insert_pair {α C F : Type} (data : knowledge) (s : wordSem.state α C F)
    (x y : Nat) (tc tl : HOL.num_map Nat) :
  data_inv {data with to_canonical := tc, to_latest := tl} s ∧ sptree.lookup x tc = none ∧
    sptree.lookup y tc = some y ∧ HOL.ODD x ∧ HOL.ODD y ∧ get_var x s = get_var y s →
      data_inv {data with to_canonical := sptree.insert x y tc, to_latest := sptree.insert y x tl} s := by
  intro h
  have hy : sptree.lookup y (sptree.insert x y tc) = some y := by
    rw [Aux.lookup_insert]
    simp [h.2.1, h.2.2.1]
  have hi := data_inv_insert_to_canonical {data with to_canonical := tc, to_latest := tl} s x y
    ⟨h.1, h.2.1, hy, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  have hxdom : sptree.domain (sptree.insert x y tc) x :=
    (Aux.domain_iff _ _).2 ⟨y, Aux.lookup_insert_same _ _ _⟩
  have hydom : sptree.domain (sptree.insert x y tc) y :=
    (Aux.domain_iff _ _).2 ⟨y, hy⟩
  simpa using (data_inv_insert_to_latest {data with to_canonical := sptree.insert x y tc, to_latest := tl} s y x
    ⟨hi, hydom, hxdom, h.2.2.2.2.2.symm⟩)
/- [HOL4 proof text removed] -/
theorem data_inv_move_pairs {α C F : Type} (ps : List (Nat × Nat)) (data : knowledge) (s : wordSem.state α C F) :
  data_inv data s ∧ HOL.ALL_DISTINCT (ps.map Prod.fst) ∧
    HOL.EVERY (fun p => sptree.lookup p.1 data.to_canonical = none ∧ sptree.lookup p.2 data.to_canonical = some p.2 ∧
      HOL.ODD p.1 ∧ get_var p.1 s = get_var p.2 s) ps →
      data_inv {data with to_canonical := map_insert ps data.to_canonical, to_latest := map_insert (ps.map (fun p => (p.2, p.1))) data.to_latest} s := by
  rintro ⟨hd, hdist, hev⟩
  induction ps with
  | nil => exact hd
  | cons p ps ih =>
    obtain ⟨x, y⟩ := p
    simp only [List.map_cons, HOL.ALL_DISTINCT] at hdist
    simp only [HOL.EVERY] at hev
    obtain ⟨⟨hx, hy, hox, he⟩, hev⟩ := hev
    have hi := ih hdist.2 hev
    have hy' : y ∉ ps.map Prod.fst := by
      intro hm
      obtain ⟨q, hq, e⟩ := List.mem_map.1 hm
      have := ((Aux.EVERY_iff _ _).1 hev q hq).1
      rw [e, hy] at this
      cases this
    exact data_inv_insert_pair data s x y (map_insert ps data.to_canonical)
      (map_insert (ps.map (fun p => (p.2, p.1))) data.to_latest)
      ⟨hi, by rw [Aux.M13PartF.lookup_map_insert_none _ _ _ hdist.1]; exact hx,
        by rw [Aux.M13PartF.lookup_map_insert_none _ _ _ hy']; exact hy, hox, (hd.1.1 y y hy).2.1, he⟩
/- HOL4: ∀data s rs vs. data_inv data s ∧ ALL_DISTINCT (MAP FST rs) ∧ get_vars (MAP SND rs) s = SOME vs ⇒ data_inv (canonicalMoveRegs data rs) (set_vars (MAP FST rs) vs s) -/
theorem canonicalMoveRegs_lemma {α C F : Type} (data : knowledge) (s : wordSem.state α C F)
    (rs : List (Nat × Nat)) (vs : List (word_loc α)) :
  data_inv data s ∧ HOL.ALL_DISTINCT (rs.map Prod.fst) ∧ get_vars (rs.map Prod.snd) s = some vs →
    data_inv (canonicalMoveRegs data rs) (set_vars (rs.map Prod.fst) vs s) := by
  rintro ⟨hd, hdist, hg⟩
  have hd1 := data_inv_register_reads (rs.map Prod.snd) data s hd
  have hcan : ∀ b ∈ rs.map Prod.snd, ¬ HOL.EVEN b →
      sptree.lookup (canonicalRegs (register_reads data (rs.map Prod.snd)) b)
        (register_reads data (rs.map Prod.snd)).to_canonical =
        some (canonicalRegs (register_reads data (rs.map Prod.snd)) b) := by
    intro b hb hev
    have hl : sptree.lookup b (register_reads data (rs.map Prod.snd)).to_canonical ≠ none := by
      rw [lookup_register_reads]
      split
      · simp
      · rename_i h
        intro h'
        exact h ⟨hb, hev, h'⟩
    cases hl' : sptree.lookup b (register_reads data (rs.map Prod.snd)).to_canonical with
    | none => exact absurd hl' hl
    | some v =>
      have e : canonicalRegs (register_reads data (rs.map Prod.snd)) b = v := by
        simp [canonicalRegs, lookup_any, hl']
      rw [e]
      exact (hd1.1.1 b v hl').1
  unfold canonicalMoveRegs
  dsimp only
  generalize register_reads data (rs.map Prod.snd) = d1 at *
  split
  · rename_i hk
    have hk' : ∀ x ∈ rs.map Prod.fst, sptree.lookup x d1.to_canonical = none := by
      intro x hx
      simpa [keep_data] using (Aux.EVERY_iff _ _).1 hk x hx
    have hd2 := (data_inv_set_vars (rs.map Prod.fst) vs d1 s ((Aux.EVERY_iff _ _).2 hk')).2 hd1
    refine data_inv_move_pairs _ d1 _ ⟨hd2, ?_, ?_⟩
    · rw [MAP_FST_lemma]
      exact Aux.M13PartF.FILTER_distinct _ _ hdist
    · rw [Aux.EVERY_iff]
      intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      obtain ⟨hqm, hq1, hq2⟩ := (Aux.M13PartF.FILTER_mem _ _ _).1 hq
      have hf : q.1 ∈ rs.map Prod.fst := List.mem_map.2 ⟨q, hqm, rfl⟩
      have hs : q.2 ∈ rs.map Prod.snd := List.mem_map.2 ⟨q, hqm, rfl⟩
      have hc := hcan q.2 hs hq2
      refine ⟨hk' _ hf, hc, Aux.M13PartF.odd_of_not_even hq1, ?_⟩
      dsimp only
      rw [Aux.M13PartF.get_set_vars_mem rs q.1 q.2 vs s s hqm hdist hg,
        get_set_vars_not_in, canonicalRegs_correct d1 q.2 s hd1]
      intro hm
      rw [hk' _ hm] at hc
      cases hc
  · exact data_inv_empty _
/- HOL4: (if x = y then y else x) = x -/
theorem if_eq_rw {α : Type} (x y : α) : (if x = y then y else x) = x := by
  by_cases h : x = y <;> simp [h]
/- HOL4: ∀a w s c td. can_mem_arith a ⇒ (evaluate (Inst (Arith a),s with <|clock := c; termdep := td|>) = (NONE,set_var (firstRegOfArith a) w s with <|clock := c; termdep := td|>) ⇔ evaluate (Inst (Arith a),s) = (NONE,set_var (firstRegOfArith a) w s) -/
theorem evaluate_arith_clock {α C F : Type} (a : arith) (w : word_loc α) (s : wordSem.state α C F) (c td : Nat) :
  can_mem_arith a →
    (evaluate (.Inst (.Arith a), {s with clock := c, termdep := td}) =
      (none, {set_var (firstRegOfArith a) w s with clock := c, termdep := td}) ↔
      evaluate (.Inst (.Arith a), s) = (none, set_var (firstRegOfArith a) w s)) := by
  intro hc
  constructor
  · intro h
    have h' := evaluate_arith_agree a w {s with clock := c, termdep := td} s
      ⟨by simpa [set_var] using h, hc, rfl⟩
    simpa [set_var] using h'
  · intro h
    have h' := evaluate_arith_agree a w s {s with clock := c, termdep := td}
      ⟨h, hc, rfl⟩
    simpa [set_var] using h'
/- HOL4: ∀op r a ofs w s c td. ¬is_store op ⇒ (evaluate (Inst (Mem op r (Addr a ofs)),s with <|clock := c; termdep := td|>) = (NONE,set_var r w s with <|clock := c; termdep := td|>) ⇔ evaluate (Inst (Mem op r (Addr a ofs)),s) = (NONE,set_var r w s) -/
theorem evaluate_load_clock {α C F : Type} (op : memop) (r a : Nat) (ofs : Int) (w : word_loc α)
    (s : wordSem.state α C F) (c td : Nat) :
  ¬ is_store op →
    (evaluate (.Inst (.Mem op r (.Addr a ofs)), {s with clock := c, termdep := td}) =
      (none, {set_var r w s with clock := c, termdep := td}) ↔
      evaluate (.Inst (.Mem op r (.Addr a ofs)), s) = (none, set_var r w s)) := by
  intro hs
  constructor
  · intro h
    have h' := evaluate_load_agree op r a ofs w {s with clock := c, termdep := td} s
      ⟨by simpa [set_var] using h, hs, rfl, rfl, rfl, rfl⟩
    simpa [set_var] using h'
  · intro h
    have h' := evaluate_load_agree op r a ofs w s {s with clock := c, termdep := td}
      ⟨h, hs, rfl, rfl, rfl, rfl⟩
    simpa [set_var] using h'
/- HOL4: ∀data r. wf_data data ⇒ wf_data (invalidate_data data r) -/
theorem wf_data_invalidate (data : knowledge) (r : Nat) : wf_data data → wf_data (invalidate_data data r) := by
  intro h
  unfold invalidate_data
  by_cases hk : keep_data data.to_canonical r
  · simp [hk, h]
  · simp [hk, wf_data_empty]
/- HOL4: ∀rs data. wf_data data ⇒ wf_data (invalidate_regs data rs) -/
theorem wf_data_invalidate_regs (rs : List Nat) (data : knowledge) : wf_data data → wf_data (invalidate_regs data rs) := by
  induction rs generalizing data with
  | nil => intro h; exact h
  | cons r rs ih =>
    intro h
    exact ih (invalidate_data data r) (wf_data_invalidate data r h)
/- HOL4: ∀data x y. wf_data data ∧ lookup x data.to_canonical = NONE ∧ lookup y (insert x y data.to_canonical) = SOME y ∧ ODD x ∧ ODD y ⇒ wf_data (data with to_canonical := insert x y data.to_canonical) -/
theorem wf_data_insert_to_canonical (data : knowledge) (x y : Nat) :
  wf_data data ∧ sptree.lookup x data.to_canonical = none ∧ sptree.lookup y (sptree.insert x y data.to_canonical) = some y ∧
    HOL.ODD x ∧ HOL.ODD y → wf_data {data with to_canonical := sptree.insert x y data.to_canonical} :=
  fun h => Aux.M13PartF.WF_canon h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
/- HOL4: ∀data x y. wf_data data ∧ x ∈ domain data.to_canonical ∧ y ∈ domain data.to_canonical ⇒ wf_data (data with to_latest := insert x y data.to_latest) -/
theorem wf_data_insert_to_latest (data : knowledge) (x y : Nat) :
  wf_data data ∧ sptree.domain data.to_canonical x ∧ sptree.domain data.to_canonical y →
    wf_data {data with to_latest := sptree.insert x y data.to_latest} := by
  rintro ⟨hd, hx, hy⟩
  unfold wf_data at *
  rcases hd with ⟨hcan, hlat, hins, har, hop, hget, hdist, hinv, hlin, hload, hlinv⟩
  refine ⟨by simpa using hcan, ?_, by simpa using hins, by simpa using har, by simpa using hop,
    by simpa using hget, by simpa using hdist, by simpa using hinv, by simpa using hlin,
    by simpa using hload, by simpa using hlinv⟩
  intro r v hv
  rw [Aux.lookup_insert] at hv
  by_cases he : r = x
  · subst r
    simp at hv
    rcases hv with rfl
    exact ⟨hx, hy⟩
  · simp [he] at hv
    exact hlat r v hv
/- HOL4: ∀data r. wf_data data ⇒ wf_data (register_read data r) -/
theorem wf_data_register_read (data : knowledge) (r : Nat) : wf_data data → wf_data (register_read data r) := by
  intro h
  unfold register_read
  by_cases hc : ¬ HOL.EVEN r ∧ keep_data data.to_canonical r
  · simp [hc]
    have hodd : HOL.ODD r := by
      rw [Aux.EVEN_iff, Aux.ODD_iff] at *
      omega
    have hnone : sptree.lookup r data.to_canonical = none := by
      simpa [keep_data] using hc.2
    apply wf_data_insert_to_canonical data r r
    exact ⟨h, hnone, Aux.lookup_insert_same _ _ _, hodd, hodd⟩
  · simp [hc, h]
/- HOL4: ∀rs data. wf_data data ⇒ wf_data (register_reads data rs) -/
theorem wf_data_register_reads (rs : List Nat) (data : knowledge) : wf_data data → wf_data (register_reads data rs) := by
  induction rs generalizing data with
  | nil => intro h; exact h
  | cons r rs ih =>
    intro h
    exact ih (register_read data r) (wf_data_register_read data r h)
/- HOL4: ∀data r n w. wf_data data ∧ lookup r data.to_canonical = SOME r ⇒ wf_data (data with instrs_mem := insert listCmp (instToNumList (Const n w)) r data.instrs_mem) -/
theorem wf_data_insert_instrs_Const (data : knowledge) (r n : Nat) (w : Int) :
  wf_data data ∧ sptree.lookup r data.to_canonical = some r →
    wf_data {data with instrs_mem := balanced_map.insert listCmp (instToNumList (.Const n w)) r data.instrs_mem} := by
  rintro ⟨hw, hr⟩
  have hinv := hw.2.2.2.2.2.2.2.1
  refine Aux.M13PartF.WF_instrs _ _ r hw hr (lookup_insert_listCmp [] _ r _ hinv).1
    (fun k => (lookup_insert_listCmp k (instToNumList (.Const n w)) r _ hinv).2) ?_ ?_
  · intro a h; simp [instToNumList] at h
  · intro op src h; simp [instToNumList, OpCurrHeapToNumList] at h
/- HOL4: ∀data r a. wf_data data ∧ lookup r data.to_canonical = SOME r ∧ can_mem_arith a ∧ in_names_set a data.to_canonical ⇒ wf_data (data with instrs_mem := insert listCmp (instToNumList (Arith a : inst)) r data.instrs_mem) -/
theorem wf_data_insert_instrs_Arith (data : knowledge) (r : Nat) (a : arith) :
  wf_data data ∧ sptree.lookup r data.to_canonical = some r ∧ can_mem_arith a ∧ in_names_set a data.to_canonical →
    wf_data {data with instrs_mem := balanced_map.insert listCmp (instToNumList (.Arith a)) r data.instrs_mem} := by
  rintro ⟨hw, hr, hc, hn⟩
  have hinv := hw.2.2.2.2.2.2.2.1
  refine Aux.M13PartF.WF_instrs _ _ r hw hr (lookup_insert_listCmp [] _ r _ hinv).1
    (fun k => (lookup_insert_listCmp k (instToNumList (.Arith a)) r _ hinv).2) ?_ ?_
  · intro a' h
    simp only [instToNumList, List.cons.injEq, true_and] at h
    have hk := arith_keys_eq (α := Unit) (C := Unit) (F := Unit) a a' ⟨hc, h.symm⟩
    refine ⟨?_, hk.1⟩
    unfold Aux.M13PartF.NAMES
    rw [hk.2.1]
    exact hn
  · intro op src h; simp [instToNumList, OpCurrHeapToNumList] at h
/- HOL4: ∀data r op src. wf_data data ∧ lookup r data.to_canonical = SOME r ∧ lookup src data.to_canonical = SOME src ⇒ wf_data (data with instrs_mem := insert listCmp (OpCurrHeapToNumList op src) r data.instrs_mem) -/
theorem wf_data_insert_instrs_OpCurrHeap (data : knowledge) (r src : Nat) (op : asm.binop) :
  wf_data data ∧ sptree.lookup r data.to_canonical = some r ∧ sptree.lookup src data.to_canonical = some src →
    wf_data {data with instrs_mem := balanced_map.insert listCmp (OpCurrHeapToNumList op src) r data.instrs_mem} := by
  rintro ⟨hw, hr, hsrc⟩
  have hinv := hw.2.2.2.2.2.2.2.1
  refine Aux.M13PartF.WF_instrs _ _ r hw hr (lookup_insert_listCmp [] _ r _ hinv).1
    (fun k => (lookup_insert_listCmp k (OpCurrHeapToNumList op src) r _ hinv).2) ?_ ?_
  · intro a h; simp [instToNumList, OpCurrHeapToNumList] at h
  · intro op' src' h
    obtain ⟨rfl, rfl⟩ := Aux.M13PartF.heap_key h
    exact hsrc
/- HOL4: ∀data r l. wf_data data ∧ lookup r data.to_canonical = SOME r ⇒ wf_data (data with instrs_mem := insert listCmp [48;l] r data.instrs_mem) -/
theorem wf_data_insert_instrs_LocValue (data : knowledge) (r l : Nat) :
  wf_data data ∧ sptree.lookup r data.to_canonical = some r →
    wf_data {data with instrs_mem := balanced_map.insert listCmp [48, l] r data.instrs_mem} := by
  rintro ⟨hw, hr⟩
  have hinv := hw.2.2.2.2.2.2.2.1
  refine Aux.M13PartF.WF_instrs _ _ r hw hr (lookup_insert_listCmp [] _ r _ hinv).1
    (fun k => (lookup_insert_listCmp k [48, l] r _ hinv).2) ?_ ?_
  · intro a h; simp [instToNumList] at h
  · intro op src h; simp [OpCurrHeapToNumList] at h
/- HOL4: ∀data r op a ofs. wf_data data ∧ lookup r data.to_canonical = SOME r ∧ lookup a data.to_canonical = SOME a ⇒ wf_data (data with loads_mem := insert listCmp (loadToNumList op a ofs) r data.loads_mem) -/
theorem wf_data_insert_loads (data : knowledge) (r a : Nat) (op : memop) (ofs : Int) :
  wf_data data ∧ sptree.lookup r data.to_canonical = some r ∧ sptree.lookup a data.to_canonical = some a →
    wf_data {data with loads_mem := balanced_map.insert listCmp (loadToNumList op a ofs) r data.loads_mem} := by
  rintro ⟨hw, hr, ha⟩
  have hinv := hw.2.2.2.2.2.2.2.2.2.2
  refine Aux.M13PartF.WF_loads _ _ r hw hr (lookup_insert_listCmp [] _ r _ hinv).1
    (fun k => (lookup_insert_listCmp k (loadToNumList op a ofs) r _ hinv).2) ?_
  intro op' a' ofs' h
  obtain ⟨rfl, rfl, rfl⟩ := Aux.M13PartF.load_key h
  exact ha
/- HOL4: ∀data r i (p:prog) data' p'. wf_data data ∧ lookup r data.to_canonical = NONE ∧ add_to_data_aux data r i p = (data',p') ∧ (¬EVEN r ⇒ wf_data ((data with to_canonical := insert r r data.to_canonical) with instrs_mem := insert listCmp i r (data with to_canonical := insert r r data.to_canonical).instrs_mem)) ⇒ wf_data data' -/
theorem wf_add_to_data_aux (data : knowledge) (r : Nat) (i : List Nat) (p : wordLang.prog)
    (data' : knowledge) (p' : wordLang.prog) :
  wf_data data ∧ sptree.lookup r data.to_canonical = none ∧
    add_to_data_aux data r i p = (data', p') ∧
    (¬ HOL.EVEN r → wf_data {{data with to_canonical := sptree.insert r r data.to_canonical} with
      instrs_mem := balanced_map.insert listCmp i r {data with to_canonical := sptree.insert r r data.to_canonical}.instrs_mem}) →
    wf_data data' := by
  rintro ⟨hd, hr, ha, ho⟩
  unfold add_to_data_aux at ha
  cases hl : balanced_map.lookup listCmp i data.instrs_mem with
  | some r' =>
    have hc : sptree.lookup r' data.to_canonical = some r' := hd.2.2.1 i r' hl
    have hne : r' ≠ r := by intro e; rw [e, hr] at hc; cases hc
    simp only [hl] at ha
    by_cases hev : HOL.EVEN r
    · simp only [if_pos hev, Prod.mk.injEq] at ha
      exact ha.1 ▸ hd
    · simp only [if_neg hev, Prod.mk.injEq] at ha
      obtain ⟨rfl, _⟩ := ha
      have hy : sptree.lookup r' (sptree.insert r r' data.to_canonical) = some r' := by
        rw [Aux.lookup_insert_ne _ _ _ _ hne]; exact hc
      have h1 := wf_data_insert_to_canonical data r r'
        ⟨hd, hr, hy, Aux.M13PartF.odd_of_not_even hev, (hd.1 r' r' hc).2.1⟩
      exact wf_data_insert_to_latest _ r' r
        ⟨h1, (Aux.domain_iff _ _).2 ⟨r', hy⟩,
          (Aux.domain_iff _ _).2 ⟨r', Aux.lookup_insert_same _ _ _⟩⟩
  | none =>
    simp only [hl] at ha
    by_cases hev : HOL.EVEN r
    · simp only [if_pos hev, Prod.mk.injEq] at ha
      exact ha.1 ▸ hd
    · simp only [if_neg hev, Prod.mk.injEq] at ha
      obtain ⟨rfl, _⟩ := ha
      have hdom : sptree.domain (sptree.insert r r data.to_canonical) r :=
        (Aux.domain_iff _ _).2 ⟨r, Aux.lookup_insert_same _ _ _⟩
      exact wf_data_insert_to_latest _ r r ⟨ho hev, hdom, hdom⟩
/- HOL4: ∀data r (w:int) data' p'. wf_data data ∧ lookup r data.to_canonical = NONE ∧ ¬EVEN r ∧ add_to_data_const data r w = (data',p') ⇒ wf_data data' -/
theorem wf_add_to_data_const (data : knowledge) (r : Nat) (w : Int)
    (data' : knowledge) (p' : wordLang.prog) :
  wf_data data ∧ sptree.lookup r data.to_canonical = none ∧ ¬ HOL.EVEN r ∧
    add_to_data_const data r w = (data', p') → wf_data data' := by
  rintro ⟨hd, hr, hev, ha⟩
  have hodd := Aux.M13PartF.odd_of_not_even hev
  unfold add_to_data_const at ha
  cases hl : balanced_map.lookup listCmp (instToNumList (.Const r w)) data.instrs_mem with
  | some r' =>
    have hc : sptree.lookup r' data.to_canonical = some r' := hd.2.2.1 _ r' hl
    have hne : r' ≠ r := by intro e; rw [e, hr] at hc; cases hc
    simp only [hl, Prod.mk.injEq] at ha
    obtain ⟨rfl, _⟩ := ha
    have hy : sptree.lookup r' (sptree.insert r r' data.to_canonical) = some r' := by
      rw [Aux.lookup_insert_ne _ _ _ _ hne]; exact hc
    have h1 := wf_data_insert_to_canonical data r r' ⟨hd, hr, hy, hodd, (hd.1 r' r' hc).2.1⟩
    exact wf_data_insert_to_latest _ r' r
      ⟨h1, (Aux.domain_iff _ _).2 ⟨r', hy⟩,
        (Aux.domain_iff _ _).2 ⟨r', Aux.lookup_insert_same _ _ _⟩⟩
  | none =>
    simp only [hl, Prod.mk.injEq] at ha
    obtain ⟨rfl, _⟩ := ha
    have hs : sptree.lookup r (sptree.insert r r data.to_canonical) = some r :=
      Aux.lookup_insert_same _ _ _
    have hdom := (Aux.domain_iff _ _).2 ⟨r, hs⟩
    have h1 := wf_data_insert_to_canonical data r r ⟨hd, hr, hs, hodd, hodd⟩
    have h2 := wf_data_insert_instrs_Const _ r r w ⟨h1, hs⟩
    exact wf_data_insert_to_latest _ r r ⟨h2, hdom, hdom⟩
/- HOL4: ∀data r i (p:prog) data' p'. wf_data data ∧ lookup r data.to_canonical = NONE ∧ add_to_load_aux data r i p = (data',p') ∧ (¬EVEN r ⇒ wf_data ((data with to_canonical := insert r r data.to_canonical) with loads_mem := insert listCmp i r (data with to_canonical := insert r r data.to_canonical).loads_mem)) ⇒ wf_data data' -/
theorem wf_add_to_load_aux (data : knowledge) (r : Nat) (i : List Nat) (p : wordLang.prog)
    (data' : knowledge) (p' : wordLang.prog) :
  wf_data data ∧ sptree.lookup r data.to_canonical = none ∧
    add_to_load_aux data r i p = (data', p') ∧
    (¬ HOL.EVEN r → wf_data {{data with to_canonical := sptree.insert r r data.to_canonical} with
      loads_mem := balanced_map.insert listCmp i r {data with to_canonical := sptree.insert r r data.to_canonical}.loads_mem}) →
    wf_data data' := by
  rintro ⟨hd, hr, ha, ho⟩
  unfold add_to_load_aux at ha
  cases hl : balanced_map.lookup listCmp i data.loads_mem with
  | some r' =>
    have hc : sptree.lookup r' data.to_canonical = some r' := hd.2.2.2.2.2.2.2.2.1 i r' hl
    have hne : r' ≠ r := by intro e; rw [e, hr] at hc; cases hc
    simp only [hl] at ha
    by_cases hev : HOL.EVEN r
    · simp only [if_pos hev, Prod.mk.injEq] at ha
      exact ha.1 ▸ hd
    · simp only [if_neg hev, Prod.mk.injEq] at ha
      obtain ⟨rfl, _⟩ := ha
      have hy : sptree.lookup r' (sptree.insert r r' data.to_canonical) = some r' := by
        rw [Aux.lookup_insert_ne _ _ _ _ hne]; exact hc
      have h1 := wf_data_insert_to_canonical data r r'
        ⟨hd, hr, hy, Aux.M13PartF.odd_of_not_even hev, (hd.1 r' r' hc).2.1⟩
      exact wf_data_insert_to_latest _ r' r
        ⟨h1, (Aux.domain_iff _ _).2 ⟨r', hy⟩,
          (Aux.domain_iff _ _).2 ⟨r', Aux.lookup_insert_same _ _ _⟩⟩
  | none =>
    simp only [hl] at ha
    by_cases hev : HOL.EVEN r
    · simp only [if_pos hev, Prod.mk.injEq] at ha
      exact ha.1 ▸ hd
    · simp only [if_neg hev, Prod.mk.injEq] at ha
      obtain ⟨rfl, _⟩ := ha
      have hdom : sptree.domain (sptree.insert r r data.to_canonical) r :=
        (Aux.domain_iff _ _).2 ⟨r, Aux.lookup_insert_same _ _ _⟩
      exact wf_data_insert_to_latest _ r r ⟨ho hev, hdom, hdom⟩
/- HOL4: ∀data name v. wf_data data ∧ lookup v data.to_canonical = NONE ∧ ODD v ∧ ALOOKUP data.gets_mem name = NONE ⇒ wf_data (data with <|to_canonical := insert v v data.to_canonical; to_latest := insert v v data.to_latest; gets_mem := (name,v)::data.gets_mem|>) -/
theorem wf_data_insert_gets (data : knowledge) (name : store_name) (v : Nat) :
  wf_data data ∧ sptree.lookup v data.to_canonical = none ∧ HOL.ODD v ∧
    HOL.ALOOKUP data.gets_mem name = none →
      wf_data {{ {data with to_canonical := sptree.insert v v data.to_canonical} with
        to_latest := sptree.insert v v data.to_latest} with gets_mem := (name, v) :: data.gets_mem} := by
  rintro ⟨hd, hv, hodd, hn⟩
  have hs : sptree.lookup v (sptree.insert v v data.to_canonical) = some v :=
    Aux.lookup_insert_same _ _ _
  have hdom := (Aux.domain_iff _ _).2 ⟨v, hs⟩
  have h1 := wf_data_insert_to_canonical data v v ⟨hd, hv, hs, hodd, hodd⟩
  have h2 := wf_data_insert_to_latest _ v v ⟨h1, hdom, hdom⟩
  refine Aux.M13PartF.WF_gets _ h2 ?_ ?_
  · intro y w hw
    rw [Aux.ALOOKUP_cons] at hw
    split at hw
    · cases hw; exact hs
    · exact h2.2.2.2.2.2.1 y w hw
  · have hdist := h2.2.2.2.2.2.2.1
    rw [Aux.ALL_DISTINCT_iff] at hdist ⊢
    simp only [List.map_cons, List.nodup_cons]
    exact ⟨(Aux.ALOOKUP_none_iff _ _).mp hn, hdist⟩
/- HOL4: ∀data x. wf_data data ⇒ wf_data (data with gets_mem := FILTER (λ(m,n). m ≠ x) data.gets_mem) -/
theorem wf_data_filter_gets (data : knowledge) (x : store_name) :
  wf_data data → wf_data {data with gets_mem := data.gets_mem.filter (fun p => p.1 ≠ x)} := by
  intro hd
  have e : data.gets_mem.filter (fun p => p.1 ≠ x) =
      HOL.FILTER (fun p : store_name × Nat => p.1 ≠ x) data.gets_mem := by
    rw [Aux.FILTER_eq]
    exact List.filter_congr (fun p _ => decide_eq_decide.2 Iff.rfl)
  have hdist := hd.2.2.2.2.2.2.1
  rw [e]
  exact Aux.M13PartF.WF_gets _ hd
    (fun y v hv => hd.2.2.2.2.2.1 y v (Aux.M13PartF.ALOOKUP_filter _ _ y v hdist hv))
    (Aux.M13PartF.FILTER_distinct _ _ hdist)
/- HOL4: ∀data x h. wf_data data ∧ ALOOKUP data.gets_mem x = NONE ∧ lookup h data.to_canonical = SOME h ⇒ wf_data (data with gets_mem := (x,h)::data.gets_mem) -/
theorem wf_data_cons_gets (data : knowledge) (x : store_name) (h : Nat) :
  wf_data data ∧ HOL.ALOOKUP data.gets_mem x = none ∧ sptree.lookup h data.to_canonical = some h →
    wf_data {data with gets_mem := (x, h) :: data.gets_mem} := by
  rintro ⟨hd, hx, hh⟩
  unfold wf_data at *
  rcases hd with ⟨hcan, hlat, hins, har, hop, hget, hdist, hinv, hlin, hload, hlinv⟩
  have hnot : x ∉ data.gets_mem.map Prod.fst :=
    (Aux.ALOOKUP_none_iff _ _).mp hx
  refine ⟨by simpa using hcan, by simpa using hlat, by simpa using hins, by simpa using har,
    by simpa using hop, ?_, ?_, by simpa using hinv, by simpa using hlin, by simpa using hload,
    by simpa using hlinv⟩
  · intro y v hv
    rw [Aux.ALOOKUP_cons] at hv
    by_cases he : x = y
    · simp [he] at hv
      rcases hv with rfl
      exact hh
    · simp [he] at hv
      exact hget y v hv
  · rw [Aux.ALL_DISTINCT_iff] at hdist ⊢
    simp only [List.map_cons, List.nodup_cons]
    exact ⟨hnot, hdist⟩
/- HOL4: ∀data v. wf_data data ∧ ODD v ⇒ wf_data (data with to_canonical := insert v (lookup_any v data.to_canonical v) data.to_canonical) -/
theorem wf_data_reinsert_canonical (data : knowledge) (v : Nat) :
  wf_data data ∧ HOL.ODD v →
    wf_data {data with to_canonical := sptree.insert v (lookup_any v data.to_canonical v) data.to_canonical} :=
  fun h => Aux.M13PartF.WF_reinsert h.1 h.2
/- HOL4: ∀d1 d2. wf_data d1 ∧ wf_data d2 ⇒ wf_data (merge_data d1 d2) -/
theorem wf_data_merge (d1 d2 : knowledge) :
  wf_data d1 ∧ wf_data d2 → wf_data (merge_data d1 d2) := by
  rintro ⟨⟨a1, _, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩, ⟨b1, _, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩⟩
  have hi := fun k v => lookup_bm_inter_eq d1.instrs_mem d2.instrs_mem k v ⟨a8, b8⟩
  have hl := fun k v => lookup_bm_inter_eq d1.loads_mem d2.loads_mem k v ⟨a11, b11⟩
  unfold merge_data
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, Aux.M13PartF.FILTER_distinct _ _ a7,
    invariant_bm_inter_eq _ _ ⟨a8, b8⟩, ?_, ?_, invariant_bm_inter_eq _ _ ⟨a11, b11⟩⟩
  · intro r v h
    have h' := Aux.M13PartF.inter_some.1 h
    exact ⟨Aux.M13PartF.inter_some.2 ⟨(a1 r v h'.1).1, (b1 r v h'.2).1⟩, (a1 r v h'.1).2⟩
  · intro r v h
    simp [sptree.lookup] at h
  · intro k v h
    have h' := (hi k v).1 h
    exact Aux.M13PartF.inter_some.2 ⟨a3 k v h'.1, b3 k v h'.2⟩
  · intro a v h
    have h' := (hi _ v).1 h
    refine ⟨?_, (a4 a v h'.1).2⟩
    have ha := (a4 a v h'.1).1
    have hb := (b4 a v h'.2).1
    unfold in_names_set at *
    rw [Aux.EVERY_iff] at *
    exact fun r hr => Aux.M13PartF.inter_some.2 ⟨ha r hr, hb r hr⟩
  · intro op src v h
    have h' := (hi _ v).1 h
    exact Aux.M13PartF.inter_some.2 ⟨a5 op src v h'.1, b5 op src v h'.2⟩
  · intro x v h
    have hm := ((Aux.M13PartF.FILTER_mem _ _ _).1 (Aux.ALOOKUP_some_mem _ _ _ h)).2
    exact Aux.M13PartF.inter_some.2
      ⟨a6 x v (Aux.M13PartF.ALOOKUP_filter _ _ x v a7 h), b6 x v hm⟩
  · intro k v h
    have h' := (hl k v).1 h
    exact Aux.M13PartF.inter_some.2 ⟨a9 k v h'.1, b9 k v h'.2⟩
  · intro op a ofs v h
    have h' := (hl _ v).1 h
    exact Aux.M13PartF.inter_some.2 ⟨a10 op a ofs v h'.1, b10 op a ofs v h'.2⟩
/- [HOL4 proof text removed] -/
theorem wf_data_move_pairs (ps : List (Nat × Nat)) (data : knowledge) :
  wf_data data ∧ HOL.EVERY (fun p => sptree.lookup p.1 data.to_canonical = none ∧
    sptree.lookup p.2 data.to_canonical = some p.2 ∧ HOL.ODD p.1 ∧ HOL.ODD p.2) ps →
    wf_data {data with to_canonical := map_insert ps data.to_canonical, to_latest := map_insert (ps.map (fun p => (p.2, p.1))) data.to_latest} :=
  fun h => Aux.M13PartF.WF_pairs ps data h.1 h.2
/- HOL4: ∀data rs. wf_data data ⇒ wf_data (canonicalMoveRegs data rs) -/
theorem wf_canonicalMoveRegs (data : knowledge) (rs : List (Nat × Nat)) :
  wf_data data → wf_data (canonicalMoveRegs data rs) := by
  intro hd
  have hd1 := wf_data_register_reads (rs.map Prod.snd) data hd
  have hcan : ∀ b ∈ rs.map Prod.snd, ¬ HOL.EVEN b →
      sptree.lookup (canonicalRegs (register_reads data (rs.map Prod.snd)) b)
        (register_reads data (rs.map Prod.snd)).to_canonical =
        some (canonicalRegs (register_reads data (rs.map Prod.snd)) b) := by
    intro b hb hev
    have hl : sptree.lookup b (register_reads data (rs.map Prod.snd)).to_canonical ≠ none := by
      rw [lookup_register_reads]
      split
      · simp
      · rename_i h
        intro h'
        exact h ⟨hb, hev, h'⟩
    cases hl' : sptree.lookup b (register_reads data (rs.map Prod.snd)).to_canonical with
    | none => exact absurd hl' hl
    | some v =>
      have e : canonicalRegs (register_reads data (rs.map Prod.snd)) b = v := by
        simp [canonicalRegs, lookup_any, hl']
      rw [e]
      exact (hd1.1 b v hl').1
  unfold canonicalMoveRegs
  dsimp only
  generalize register_reads data (rs.map Prod.snd) = d1 at *
  split
  · rename_i hk
    refine wf_data_move_pairs _ d1 ⟨hd1, ?_⟩
    rw [Aux.EVERY_iff]
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    obtain ⟨hqm, hq1, hq2⟩ := (Aux.M13PartF.FILTER_mem _ _ _).1 hq
    have hc := hcan q.2 (List.mem_map.2 ⟨q, hqm, rfl⟩) hq2
    exact ⟨by simpa [keep_data] using (Aux.EVERY_iff _ _).1 hk q.1 (List.mem_map.2 ⟨q, hqm, rfl⟩),
      hc, Aux.M13PartF.odd_of_not_even hq1, (hd1.1 _ _ hc).2.1⟩
  · exact wf_data_empty
/- HOL4: ∀data x. wf_data data ⇒ lookup (canonicalRegs data x) data.to_canonical = SOME (canonicalRegs data x) ∨ lookup (canonicalRegs data x) data.to_canonical = NONE -/
theorem canonicalRegs_self_or_fresh_wf (data : knowledge) (x : Nat) :
  wf_data data →
    sptree.lookup (canonicalRegs data x) data.to_canonical = some (canonicalRegs data x) ∨
      sptree.lookup (canonicalRegs data x) data.to_canonical = none := by
  intro hw
  unfold canonicalRegs lookup_any
  cases h : sptree.lookup x data.to_canonical with
  | none => simp [h]
  | some v => exact Or.inl (hw.1 x v h |>.1)
/- HOL4: ∀data r1 x. wf_data data ∧ lookup r1 data.to_canonical = NONE ⇒ lookup (canonicalRegs' r1 data x) data.to_canonical = SOME (canonicalRegs' r1 data x) ∨ lookup (canonicalRegs' r1 data x) data.to_canonical = NONE -/
theorem canonicalRegs'_self_or_fresh_wf (data : knowledge) (r1 x : Nat) :
  wf_data data ∧ sptree.lookup r1 data.to_canonical = none →
    sptree.lookup (canonicalRegs' r1 data x) data.to_canonical = some (canonicalRegs' r1 data x) ∨
      sptree.lookup (canonicalRegs' r1 data x) data.to_canonical = none := by
  rintro hw
  unfold canonicalRegs' canonicalRegs lookup_any
  cases h : sptree.lookup x data.to_canonical with
  | none => simp [h]
  | some v =>
    have hv := hw.1.1 x v h
    by_cases he : v = r1
    · have hvr : sptree.lookup r1 data.to_canonical = some r1 := by simpa [he] using hv.1
      rw [hvr] at hw
      have hf : False := by simpa using hw.2
      exact False.elim hf
    · simp [h, he, hv.1]
/- HOL4: ∀a tc x. in_names_set a tc ⇒ in_names_set a (insert x x tc) -/
theorem in_names_set_insert_self (a : arith) (tc : HOL.num_map Nat) (x : Nat) :
  in_names_set a tc → in_names_set a (sptree.insert x x tc) := by
  intro h
  unfold in_names_set at *
  rw [Aux.EVERY_iff] at h ⊢
  intro r hr
  rw [Aux.lookup_insert]
  by_cases he : r = x
  · simp [he]
  · simpa [he, Ne.symm he] using h r hr
/- HOL4: ∀a data. EVERY ODD (arithReads a) ∧ EVERY (λw. lookup w data.to_canonical = NONE ∨ lookup w data.to_canonical = SOME w) (arithReads a) ⇒ in_names_set a (register_reads data (arithReads a)).to_canonical -/
theorem in_names_set_register_reads (a : arith) (data : knowledge) :
  HOL.EVERY HOL.ODD (arithReads a) ∧
    HOL.EVERY (fun w => sptree.lookup w data.to_canonical = none ∨
      sptree.lookup w data.to_canonical = some w) (arithReads a) →
    in_names_set a (register_reads data (arithReads a)).to_canonical := by
  rintro ⟨hodd, hself⟩
  unfold in_names_set
  rw [Aux.EVERY_iff]
  intro w hw
  rw [lookup_register_reads]
  have ho := (_root_.Aux.EVERY_iff _ _).mp hodd w hw
  have hs := (_root_.Aux.EVERY_iff _ _).mp hself w hw
  have hne : ¬ HOL.EVEN w := by
    rw [Aux.EVEN_iff] at *
    rw [Aux.ODD_iff] at ho
    omega
  rcases hs with hs | hs <;> simp [hw, hne, hs]
/- HOL4: ∀data (a:arith). wf_data data ∧ can_mem_arith (canonicalArith data a) ∧ lookup (firstRegOfArith a) data.to_canonical = NONE ⇒ EVERY (λw. lookup w data.to_canonical = NONE ∨ lookup w data.to_canonical = SOME w) (arithReads (canonicalArith data a)) -/
theorem canonicalArith_reads_self_or_fresh (data : knowledge) (a : arith) :
  wf_data data ∧ can_mem_arith (canonicalArith data a) ∧
    sptree.lookup (firstRegOfArith a) data.to_canonical = none →
    HOL.EVERY (fun w => sptree.lookup w data.to_canonical = none ∨
      sptree.lookup w data.to_canonical = some w) (arithReads (canonicalArith data a)) :=
  fun h => Aux.M13PartF.arith_reads_sf h.1 a h.2.1 h.2.2
/- HOL4: ∀v v1 res s' data p' data'. evaluate (v,v1) = (res,s') ∧ flat_exp_conventions v ∧ data_inv data v1 ∧ res ≠ SOME Error ∧ word_cse data v = (data',p') ⇒ evaluate (p',v1) = (res,s') ∧ (res = NONE ⇒ data_inv data' s') -/
theorem comp_correct {α C F : Type} (v : wordLang.prog) (v1 : wordSem.state α C F)
    (res : Option (result α)) (s' : wordSem.state α C F) (data : knowledge)
    (p' : wordLang.prog) (data' : knowledge) :
  evaluate (v, v1) = (res, s') ∧ flat_exp_conventions v ∧ data_inv data v1 ∧
    res ≠ some .Error ∧ word_cse data v = (data', p') →
      evaluate (p', v1) = (res, s') ∧ (res = none → data_inv data' s') := by
  have hI : ∀ (data : knowledge) (s : wordSem.state α C F) (r : Nat), data_inv data s →
      data_inv (invalidate_data data r) s ∧
        sptree.lookup r (invalidate_data data r).to_canonical = none := fun data s r h =>
    ⟨data_inv_invalidate_regs [r] data s h, lookup_invalidate_regs [r] data r (by simp)⟩
  have hS : ∀ (data : knowledge) (s : wordSem.state α C F) (r : Nat) (w : word_loc α),
      sptree.lookup r data.to_canonical = none → data_inv data s → data_inv data (set_var r w s) :=
    fun data s r w hr h => (data_inv_set_var data s r w hr).2 h
  refine evaluate_ind (α := α) (C := C) (F := F) (fun x => ∀ (res : Option (result α))
    (s' : wordSem.state α C F) (data : knowledge) (p' : wordLang.prog) (data' : knowledge),
    evaluate x = (res, s') ∧ flat_exp_conventions x.1 ∧ data_inv data x.2 ∧ res ≠ some .Error ∧
      word_cse data x.1 = (data', p') →
        evaluate (p', x.2) = (res, s') ∧ (res = none → data_inv data' s'))
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    v v1 res s' data p' data'
  · -- Skip
    rintro s res s' data p' data' ⟨he, hf, hd, hr, hw⟩
    simp only [word_cse, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    refine ⟨he, fun _ => ?_⟩
    simp only [evaluate, Prod.mk.injEq] at he
    exact he.2 ▸ hd
  · -- Alloc
    rintro n names s res s' data p' data' ⟨he, hf, hd, hr, hw⟩
    simp only [word_cse, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    exact ⟨he, fun _ => data_inv_empty _⟩
  · -- StoreConsts
    rintro t1 t2 addr offset words s res s' data p' data' ⟨he, hf, hd, hr, hw⟩
    simp only [word_cse, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    refine ⟨he, ?_⟩
    rintro rfl
    have hd1 := data_inv_invalidate_regs [t1, t2, addr, offset] data s hd
    have hl := fun r (h : r ∈ [t1, t2, addr, offset]) =>
      lookup_invalidate_regs [t1, t2, addr, offset] data r h
    generalize invalidate_regs data [t1, t2, addr, offset] = d1 at *
    simp only [evaluate] at he
    repeat' split at he
    all_goals cases he
    refine hS _ _ _ _ (hl addr (by simp)) (hS _ _ _ _ (hl offset (by simp)) ?_)
    refine (data_inv_unset_var {d1 with loads_mem := balanced_map.empty} _ _ (hl t1 (by simp))).2
      ((data_inv_unset_var {d1 with loads_mem := balanced_map.empty} _ _ (hl t2 (by simp))).2 ?_)
    exact data_inv_memory d1 s _ hd1
  · -- Move
    rintro pri moves s res s' data p' data' ⟨he, hf, hd, hr, hw⟩
    simp only [word_cse, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    refine ⟨he, ?_⟩
    rintro rfl
    simp only [evaluate] at he
    repeat' split at he
    all_goals cases he
    exact canonicalMoveRegs_lemma data s moves _ ⟨hd, by assumption, by assumption⟩
  · -- Inst
    rintro i s res s' data p' data' ⟨he, hf, hd, hr, hw⟩
    dsimp only at hd hw ⊢
    cases hi : wordSem.inst i s with
    | none =>
      simp only [evaluate, hi, Prod.mk.injEq] at he
      exact absurd he.1.symm hr
    | some t =>
      have he0 := he
      simp only [evaluate, hi, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      cases i with
      | Skip =>
        simp only [word_cse, word_cseInst, Prod.mk.injEq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        refine ⟨he0, fun _ => ?_⟩
        simp only [wordSem.inst, Option.some.injEq] at hi
        exact hi ▸ hd
      | Const r w =>
        obtain ⟨hd1, hr1⟩ := hI data s r hd
        simp only [word_cse, word_cseInst] at hw
        generalize invalidate_data data r = d1 at *
        simp only [wordSem.inst, assign, word_exp, Option.map_some, Option.some.injEq] at hi
        subst hi
        by_cases hev : HOL.EVEN r
        · simp only [if_pos hev, Prod.mk.injEq] at hw
          obtain ⟨rfl, rfl⟩ := hw
          exact ⟨he0, fun _ => hS _ _ _ _ hr1 hd1⟩
        · simp only [if_neg hev] at hw
          have h := add_to_data_const_correct d1 s r w data' p' ⟨hd1, hr1, hev, hw⟩
          exact ⟨h.1, fun _ => h.2⟩
      | Arith a =>
        have hd1 := data_inv_invalidate_regs (arithWrites a) data s hd
        have hl := fun r (h : r ∈ arithWrites a) => lookup_invalidate_regs (arithWrites a) data r h
        simp only [word_cse, word_cseInst] at hw
        generalize invalidate_regs data (arithWrites a) = d1 at *
        split at hw
        · rename_i hc
          have hi' := hi
          rw [← canonicalArith_correct d1 s a hd1, Aux.M13PartF.inst_aval _ s hc.1,
            firstRegOfArith_canonicalArith, Option.map_eq_some_iff] at hi'
          obtain ⟨w, _, rfl⟩ := hi'
          have h := add_to_data_Arith_correct d1 s a _ _ w data' p'
            ⟨hd1, hl _ (Aux.M13PartF.firstReg_mem a), rfl, hc.1, hc.2, rfl, he0, hw⟩
          exact ⟨h.1, fun _ => h.2⟩
        · simp only [Prod.mk.injEq] at hw
          obtain ⟨rfl, rfl⟩ := hw
          exact ⟨he0, fun _ => Aux.M13PartF.arith_writes (fun u => data_inv d1 u) a s t
            (fun r hm w u hu => hS _ _ _ _ (hl r hm) hu) hd1 hi⟩
      | Mem op r ad =>
        obtain ⟨a, ofs⟩ := ad
        simp only [word_cse, word_cseInst] at hw
        by_cases hst : is_store op
        · simp only [if_pos hst, Prod.mk.injEq] at hw
          obtain ⟨rfl, rfl⟩ := hw
          obtain ⟨m, rfl⟩ := Aux.M13PartF.store_writes op r a ofs s t hst hi
          exact ⟨he0, fun _ => data_inv_memory data s m hd⟩
        · simp only [if_neg hst] at hw
          obtain ⟨w, rfl⟩ := Aux.M13PartF.load_writes op r a ofs s t hst hi
          obtain ⟨hd1, hr1⟩ := hI data s r hd
          generalize invalidate_data data r = d1 at *
          split at hw
          · simp only [Prod.mk.injEq] at hw
            obtain ⟨rfl, rfl⟩ := hw
            exact ⟨he0, fun _ => hS _ _ _ _ hr1 hd1⟩
          · rename_i hc
            simp only [not_or] at hc
            have h := add_to_load_correct d1 s op r a _ ofs w data' p'
              ⟨hd1, hr1, rfl, hst, hc.1, hc.2.1, hc.2.2, he0, hw⟩
            exact ⟨h.1, fun _ => h.2⟩
      | FP f =>
        have hd1 := data_inv_invalidate_regs (fpWrites f) data s hd
        have hl := fun r (h : r ∈ fpWrites f) => lookup_invalidate_regs (fpWrites f) data r h
        simp only [word_cse, word_cseInst, Prod.mk.injEq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        exact ⟨he0, fun _ => Aux.M13PartF.fp_writes (fun u => data_inv _ u) f s t
          (fun r hm w u hu => hS _ _ _ _ (hl r hm) hu)
          (fun r w u hu => data_inv_state_agree _ u _ ⟨hu, rfl, rfl, rfl, rfl, rfl⟩) hd1 hi⟩
  · -- Assign
    rintro n e s res s' data p' data' ⟨he, hf, hd, hr, hw⟩
    exact False.elim hf
  · -- Get
    rintro n name s res s' data p' data' ⟨he, hf, hd, hr, hw⟩
    dsimp only at hd ⊢
    obtain ⟨hd1, hr1⟩ := hI data s n hd
    simp only [word_cse] at hw
    generalize invalidate_data data n = d1 at *
    have he0 := he
    simp only [evaluate] at he
    cases hg : get_store name s with
    | none => simp only [hg, Prod.mk.injEq] at he; exact absurd he.1.symm hr
    | some w =>
      simp only [hg, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have hd2 := hS d1 s n w hr1 hd1
      have hns : get_var n (set_var n w s) = some w := by
        simp [get_var, set_var, Aux.lookup_insert_same]
      cases ha : HOL.ALOOKUP d1.gets_mem name with
      | none =>
        simp only [ha] at hw
        split at hw
        · simp only [Prod.mk.injEq] at hw
          obtain ⟨rfl, rfl⟩ := hw
          exact ⟨he0, fun _ => hd2⟩
        · rename_i hev
          simp only [Prod.mk.injEq] at hw
          obtain ⟨rfl, rfl⟩ := hw
          exact ⟨he0, fun _ => data_inv_insert_gets d1 (set_var n w s) name n w
            ⟨hd2, hr1, Aux.M13PartF.odd_of_not_even hev, ha, hg, hns⟩⟩
      | some k =>
        have hc : sptree.lookup k d1.to_canonical = some k := hd1.1.2.2.2.2.2.1 name k ha
        have hne : k ≠ n := by intro e; rw [e, hr1] at hc; cases hc
        obtain ⟨w', hw1, hw2⟩ := hd1.2.2.2.2.2.2.2.1 name k ha
        have hww : w' = w := Option.some.inj (hw1.symm.trans hg)
        subst hww
        have hk : get_var (lookup_any k d1.to_latest k) s = some w' := by
          unfold lookup_any
          cases hla : sptree.lookup k d1.to_latest with
          | none => exact hw2
          | some j => exact (hd1.2.2.1 k j hla).symm.trans hw2
        simp only [ha] at hw
        split at hw
        · simp only [Prod.mk.injEq] at hw
          obtain ⟨rfl, rfl⟩ := hw
          exact ⟨evaluate_Move1 1 n _ w' s hk, fun _ => hd2⟩
        · rename_i hev
          simp only [Prod.mk.injEq] at hw
          obtain ⟨rfl, rfl⟩ := hw
          refine ⟨evaluate_Move1 1 n _ w' s hk, fun _ => ?_⟩
          refine data_inv_insert_pair d1 (set_var n w' s) n k d1.to_canonical d1.to_latest
            ⟨hd2, hr1, hc, Aux.M13PartF.odd_of_not_even hev, (hd1.1.1 k k hc).2.1, ?_⟩
          rw [hns]
          simpa [get_var, set_var, Aux.lookup_insert, hne] using hw2.symm
  · -- Set
    rintro x e s res s' data p' data' ⟨he, hf, hd, hr, hw⟩
    dsimp only at hd ⊢
    cases e with
    | Var n =>
      have he0 := he
      simp only [evaluate, word_exp] at he
      split at he
      · simp only [Prod.mk.injEq] at he; exact absurd he.1.symm hr
      cases hg : get_var n s with
      | none => simp only [hg, Prod.mk.injEq] at he; exact absurd he.1.symm hr
      | some w =>
        simp only [hg, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        simp only [word_cse] at hw
        by_cases hx : x = store_name.CurrHeap
        · simp only [if_pos hx, Prod.mk.injEq] at hw
          obtain ⟨rfl, rfl⟩ := hw
          exact ⟨he0, fun _ => data_inv_empty _⟩
        · simp only [if_neg hx, dest_Var] at hw
          have e1 : data.gets_mem.filter (fun p => p.1 ≠ x) =
              HOL.FILTER (fun p : store_name × Nat => p.1 ≠ x) data.gets_mem := by
            rw [Aux.FILTER_eq]
            exact List.filter_congr (fun p _ => decide_eq_decide.2 Iff.rfl)
          have hd2 := data_inv_filter_gets data s x hd
          rw [e1] at hd2
          have hno : HOL.ALOOKUP (HOL.FILTER (fun p : store_name × Nat => p.1 ≠ x) data.gets_mem) x = none := by
            rw [Aux.ALOOKUP_none_iff]
            intro hm
            obtain ⟨q, hq, e⟩ := List.mem_map.1 hm
            exact ((Aux.M13PartF.FILTER_mem _ _ _).1 hq).2 e
          generalize HOL.FILTER (fun p : store_name × Nat => p.1 ≠ x) data.gets_mem = gs at *
          have hd3 := data_inv_set_store _ s x w ⟨hd2, hx, hno⟩
          split at hw
          · simp only [Prod.mk.injEq] at hw
            obtain ⟨rfl, rfl⟩ := hw
            exact ⟨he0, fun _ => hd3⟩
          · rename_i hev
            simp only [Prod.mk.injEq] at hw
            obtain ⟨rfl, rfl⟩ := hw
            refine ⟨he0, fun _ => ?_⟩
            have hd4 := data_inv_reinsert_canonical _ _ n ⟨hd3, Aux.M13PartF.odd_of_not_even hev⟩
            refine data_inv_cons_gets _ (set_store x w s) x (canonicalRegs data n) w
              ⟨hd4, hno, ?_, Aux.M13PartF.flookup_same _ _ _, ?_⟩
            · dsimp only
              rw [Aux.lookup_insert]
              split
              · rfl
              · rcases Aux.M13PartF.canon_sf hd.1 n with h | h
                · rename_i hne
                  exfalso
                  apply hne
                  unfold canonicalRegs lookup_any at h ⊢
                  cases hl : sptree.lookup n data.to_canonical with
                  | none => rfl
                  | some k =>
                    simp only [hl] at h
                    rw [(hd.1.1 n k hl).1] at h
                    cases h
                · exact h
            · exact (canonicalRegs_correct data n s hd).trans hg
    | _ => exact False.elim hf
  · -- OpCurrHeap
    rintro b dst src s res s' data p' data' ⟨he, hf, hd, hr, hw⟩
    dsimp only at hd ⊢
    obtain ⟨hd1, hr1⟩ := hI data s dst hd
    simp only [word_cse] at hw
    generalize invalidate_data data dst = d1 at *
    have he0 := he
    rw [evaluate] at he
    cases hg : word_exp s (.Op b [.Var src, .Lookup .CurrHeap]) with
    | none => simp only [hg, Prod.mk.injEq] at he; exact absurd he.1.symm hr
    | some w =>
      simp only [hg, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      split at hw
      · simp only [Prod.mk.injEq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        exact ⟨he0, fun _ => hS _ _ _ _ hr1 hd1⟩
      · rename_i hc
        simp only [not_or] at hc
        have h := add_to_data_OpCurrHeap_correct d1 s b dst src _ w data' p'
          ⟨hd1, hr1, rfl, hc.1, hc.2, hg, hw⟩
        exact ⟨h.1, fun _ => h.2⟩
  · -- Store
    rintro e n s res s' data p' data' ⟨he, hf, hd, hr, hw⟩
    exact False.elim hf
  · -- Tick
    rintro s res s' data p' data' ⟨he, hf, hd, hr, hw⟩
    simp only [word_cse, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    refine ⟨he, ?_⟩
    rintro rfl
    simp only [evaluate] at he
    split at he <;> cases he
    exact data_inv_clock data s (s.clock - 1) s.termdep hd
  · -- MustTerminate
    rintro p s ih res s' data p' data' ⟨he, hf, hd, hr, hw⟩
    dsimp only at hd ih ⊢
    rcases h1 : word_cse data p with ⟨d1, q⟩
    simp only [word_cse, h1, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    simp only [evaluate] at he ⊢
    split at he
    · cases he; exact absurd rfl hr
    · rename_i htd
      rw [if_neg htd]
      rcases h2 : evaluate (p, {s with clock := MustTerminate_limit α, termdep := s.termdep - 1}) with ⟨r1, s1⟩
      simp only [h2] at he
      split at he
      · cases he; exact absurd rfl hr
      · rename_i hto
        cases he
        have h3 := ih htd _ _ data q d1 ⟨h2, hf, data_inv_clock data s _ _ hd, hr, h1⟩
        rw [h3.1]
        simp only [if_neg hto]
        exact ⟨by trivial, fun hn => data_inv_clock d1 s1 _ _ (h3.2 hn)⟩
  · -- Seq
    rintro c1 c2 s ⟨ih2, ih1⟩ res s' data p' data' ⟨he, hf, hd, hr, hw⟩
    dsimp only at hd ih1 ih2 ⊢
    rcases h1 : word_cse data c1 with ⟨d1, q1⟩
    rcases h2 : word_cse d1 c2 with ⟨d2, q2⟩
    simp only [word_cse, h1, h2, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    simp only [evaluate, fix_clock_evaluate] at he ⊢
    rcases h3 : evaluate (c1, s) with ⟨r1, s1⟩
    simp only [h3] at he
    by_cases hn : r1 = none
    · subst hn
      rw [if_pos rfl] at he
      have h4 := ih1 _ _ data q1 d1 ⟨h3, hf.1, hd, by simp, h1⟩
      rw [h4.1]
      simp only [if_true]
      exact ih2 none s1 ⟨h3.symm, rfl⟩ _ _ d1 q2 d2 ⟨he, hf.2, h4.2 rfl, hr, h2⟩
    · rw [if_neg hn] at he
      cases he
      have h4 := ih1 _ _ data q1 d1 ⟨h3, hf.1, hd, hr, h1⟩
      rw [h4.1]
      simp only [if_neg hn]
      exact ⟨by trivial, fun h => absurd h hn⟩
  · -- Return
    rintro n ms s res s' data p' data' ⟨he, hf, hd, hr, hw⟩
    simp only [word_cse, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    refine ⟨he, ?_⟩
    rintro rfl
    simp only [evaluate] at he
    split at he <;> cases he
  · -- Raise
    rintro n s res s' data p' data' ⟨he, hf, hd, hr, hw⟩
    simp only [word_cse, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    refine ⟨he, ?_⟩
    rintro rfl
    simp only [evaluate] at he
    repeat' split at he
    all_goals cases he
  · -- Break
    rintro n s res s' data p' data' ⟨he, hf, hd, hr, hw⟩
    simp only [word_cse, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    refine ⟨he, ?_⟩
    rintro rfl
    simp [evaluate] at he
  · -- Continue
    rintro n s res s' data p' data' ⟨he, hf, hd, hr, hw⟩
    simp only [word_cse, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    refine ⟨he, ?_⟩
    rintro rfl
    simp [evaluate] at he
  · -- If
    rintro cmp r1 ri c1 c2 s ⟨ih1, ih2⟩ res s' data p' data' ⟨he, hf, hd, hr, hw⟩
    dsimp only at hd ih1 ih2 ⊢
    rcases h1 : word_cse data c1 with ⟨d1, q1⟩
    rcases h2 : word_cse data c2 with ⟨d2, q2⟩
    simp only [word_cse, h1, h2, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    have w1 := word_cse_wf_data c1 data d1 q1 ⟨hd.1, h1⟩
    have w2 := word_cse_wf_data c2 data d2 q2 ⟨hd.1, h2⟩
    simp only [evaluate] at he ⊢
    cases hx : get_var r1 s with
    | none => simp only [hx, Prod.mk.injEq] at he; exact absurd he.1.symm hr
    | some x =>
      cases hy : get_var_imm ri s with
      | none => simp only [hx, hy, Prod.mk.injEq] at he; exact absurd he.1.symm hr
      | some y =>
        cases hz : word_cmp cmp x y with
        | none => simp only [hx, hy, hz, Prod.mk.injEq] at he; exact absurd he.1.symm hr
        | some b =>
          simp only [hx, hy, hz] at he ⊢
          by_cases hb : b
          · rw [if_pos hb] at he ⊢
            have h := ih1 _ _ x y b ⟨rfl, hx, hy, hz, hb⟩ _ _ data q1 d1 ⟨he, hf.1, hd, hr, h1⟩
            exact ⟨h.1, fun hn => data_inv_merge_l d1 d2 s' ⟨w1, w2, (h.2 hn).2⟩⟩
          · rw [if_neg hb] at he ⊢
            have h := ih2 _ _ x y b ⟨rfl, hx, hy, hz, hb⟩ _ _ data q2 d2 ⟨he, hf.2, hd, hr, h2⟩
            exact ⟨h.1, fun hn => data_inv_merge_r d1 d2 s' ⟨w1, w2, (h.2 hn).2⟩⟩
  · -- Loop
    rintro names c exits s ⟨ih2, ih1⟩ res s' data p' data' ⟨he, hf, hd, hr, hw⟩
    dsimp only at hd ih1 ih2 ⊢
    rcases h1 : word_cse empty_data c with ⟨d1, q⟩
    have hl := (evaluate_def (α := α) (C := C) (F := F)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    simp only [word_cse, h1, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    refine ⟨?_, fun _ => data_inv_empty _⟩
    rw [hl] at he ⊢
    cases hc : cut_state (names, HOL.LN) s with
    | none => simp only [hc, Prod.mk.injEq] at he; exact absurd he.1.symm hr
    | some u =>
      simp only [hc] at he ⊢
      rcases h2 : evaluate (c, u) with ⟨r1, s1⟩
      simp only [h2] at he
      have hne : r1 ≠ some .Error := by
        rintro rfl
        simp only [cont_loop, exit_loop, if_false, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at he
        exact hr he.1.symm
      have h3 := ih1 u hc _ _ empty_data q d1 ⟨h2, hf, data_inv_empty _, hne, h1⟩
      simp only [h3.1]
      split at he
      · rename_i hcl
        rw [if_pos hcl]
        split at he
        · rename_i h0
          rw [if_pos h0]; exact he
        · rename_i h0
          rw [if_neg h0]
          exact (ih2 u r1 s1 ⟨hc, h2.symm, hcl, h0⟩ _ _ empty_data (.Loop names q exits) empty_data
            ⟨he, hf, data_inv_empty _, hr, by simp only [STOP, word_cse, h1]⟩).1
      · rename_i hcl
        rw [if_neg hcl]; exact he
  · -- LocValue
    rintro r l s res s' data p' data' ⟨he, hf, hd, hr, hw⟩
    dsimp only at hd ⊢
    obtain ⟨hd1, hr1⟩ := hI data s r hd
    simp only [word_cse] at hw
    simp only [evaluate] at he
    split at he
    · rename_i hc
      cases he
      have h := add_to_data_LocValue_correct _ s r l data' p' ⟨hd1, hr1, hc, hw⟩
      exact ⟨h.1, fun _ => h.2⟩
    · cases he; exact absurd rfl hr
  · -- Install
    rintro ptr len cptr dptr dptr_end names s res s' data p' data' ⟨he, hf, hd, hr, hw⟩
    simp only [word_cse, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    exact ⟨he, fun _ => data_inv_empty _⟩
  · -- DataBufferWrite
    rintro r1 r2 s res s' data p' data' ⟨he, hf, hd, hr, hw⟩
    simp only [word_cse, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    refine ⟨he, ?_⟩
    rintro rfl
    simp only [evaluate] at he
    repeat' split at he
    all_goals cases he
    exact data_inv_state_agree data s _ ⟨hd, rfl, rfl, rfl, rfl, rfl⟩
  · -- FFI
    rintro ix ptr1 len1 ptr2 len2 names s res s' data p' data' ⟨he, hf, hd, hr, hw⟩
    simp only [word_cse, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    exact ⟨he, fun _ => data_inv_empty _⟩
  · -- ShareInst
    rintro op n e s res s' data p' data' ⟨he, hf, hd, hr, hw⟩
    dsimp only at hd ⊢
    simp only [word_cse, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    refine ⟨he, ?_⟩
    rintro rfl
    simp only [evaluate] at he
    split at he
    · by_cases hst : is_store op
      · rw [if_pos hst]
        obtain ⟨f, rfl⟩ := Aux.M13PartF.share_store op n _ s s' hst he
        exact data_inv_state_agree data s _ ⟨hd, rfl, rfl, rfl, rfl, rfl⟩
      · rw [if_neg hst]
        obtain ⟨w, f, rfl⟩ := Aux.M13PartF.share_load op n _ s s' hst he
        obtain ⟨hd1, hr1⟩ := hI data s n hd
        exact hS _ _ _ _ hr1 (data_inv_state_agree _ s _ ⟨hd1, rfl, rfl, rfl, rfl, rfl⟩)
    · cases he
  · -- Call
    rintro ret dest args handler s _ res s' data p' data' ⟨he, hf, hd, hr, hw⟩
    simp only [word_cse, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    exact ⟨he, fun _ => data_inv_empty _⟩
  · -- PtrEq
    rintro dst r1 r2 t f s res s' data p' data' ⟨he, hf, hd, hr, hw⟩
    dsimp only at hd ⊢
    simp only [word_cse, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    refine ⟨he, ?_⟩
    rintro rfl
    obtain ⟨hd1, hr1⟩ := hI data s dst hd
    simp only [evaluate] at he
    repeat' split at he
    all_goals cases he
    all_goals
      exact hS _ _ _ _ hr1 (data_inv_state_agree _ s _ ⟨hd1, rfl, rfl, rfl, rfl, rfl⟩)
/- HOL4: evaluate (p,s) = (res,s1) ∧ flat_exp_conventions p ∧ res ≠ SOME Error ⇒ evaluate (word_common_subexp_elim p,s) = (res,s1) -/
theorem word_common_subexp_elim_correct {α C F : Type} (p : wordLang.prog) (s : wordSem.state α C F)
    (res : Option (result α)) (s1 : wordSem.state α C F) :
  evaluate (p, s) = (res, s1) ∧ flat_exp_conventions p ∧ res ≠ some .Error →
    evaluate (word_common_subexp_elim p, s) = (res, s1) :=
  fun h => (comp_correct p s res s1 empty_data (word_cse empty_data p).2 (word_cse empty_data p).1
    ⟨h.1, h.2.1, data_inv_empty s, h.2.2, rfl⟩).1
/- HOL4: every_inst distinct_tar_reg p ⇒ every_inst distinct_tar_reg (word_common_subexp_elim p) -/
theorem every_inst_distinct_tar_reg_word_common_subexp_elim (p : wordLang.prog) :
  every_inst distinct_tar_reg p → every_inst distinct_tar_reg (word_common_subexp_elim p) :=
  fun h => word_cse_every_inst_distinct_tar_reg p empty_data (word_cse empty_data p).1 _ ⟨h, rfl⟩
/- HOL4: pre_alloc_conventions p ⇒ pre_alloc_conventions (word_common_subexp_elim p) -/
theorem pre_alloc_conventions_word_common_subexp_elim (p : wordLang.prog) :
  pre_alloc_conventions p → pre_alloc_conventions (word_common_subexp_elim p) :=
  fun h => word_cse_pre_alloc_conventions p empty_data (word_cse empty_data p).1 _ ⟨h, rfl⟩
/- HOL4: full_inst_ok_less ac p ⇒ full_inst_ok_less ac (word_common_subexp_elim p) -/
theorem full_inst_ok_less_word_common_subexp_elim (ac : asm.asm_config) (p : wordLang.prog) :
  full_inst_ok_less ac p → full_inst_ok_less ac (word_common_subexp_elim p) :=
  fun h => word_cse_full_inst_ok_less p empty_data (word_cse empty_data p).1 ac _ ⟨h, rfl⟩

end word_cseProof
