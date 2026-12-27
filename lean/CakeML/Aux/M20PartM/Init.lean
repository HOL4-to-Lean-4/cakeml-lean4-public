import CakeML.Compiler.Backend.Proofs.DataToWordGcProof
import CakeML.Compiler.Backend.Proofs.WordToStackProof
import CakeML.Aux.M20PartM.Basic

noncomputable section
namespace Aux.M20PartM
open Classical HOL stackProps stack_to_lab
open labLang hiding prog
open misc (append app_list)
open stackLang (prog)
open backend_common (metadata)
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false


open stack_removeProof stackLang wordSem
open data_to_word_gcProof (init_store_ok)
open misc (word_list_exists good_dimindex)
open set_sep (fun2set)
open asm (arch_width)
open sptree (fromAList)
set_option maxRecDepth 3000
variable {α β γ : Type}
variable (aw : arch_width) (gen : Prop) (mh : Nat) (bm : List (word α)) (ds : Nat)
    (o : Nat → β × List (Nat × stackLang.prog × metadata) × List (word α))
    (jump : Prop) (off : Int × Int) (k : Nat) (code : spt (stackLang.prog × metadata))
    (s : stackSem.state α β γ)

theorem optFacts (r : stackSem.state α β γ)
    (he : make_init_opt aw gen mh bm ds o jump off k code s = some r) :
    (∃ lim, init_prop gen mh ds lim r) ∧ r.bitmaps = bm ∧ r.data_buffer.space_left = ds ∧
    r.code = code ∧ r.compile_oracle = o ∧ r.use_alloc ≠ true := by
  unfold make_init_opt at he
  repeat' split at he
  all_goals cases he
  exact ⟨⟨_,by assumption⟩,rfl,rfl,rfl,rfl,by simp [init_reduce,K]⟩

theorem subLookup {t : fmap store_name (word_loc α)} {u : store_name} {v : word_loc α}
    (h : FLOOKUP t u = some v) (hne : u ≠ Handler) : FLOOKUP (fdomsub t Handler) u = some v := by
  simpa [FLOOKUP, fdomsub, DRESTRICT, COMPL, INSERT, EMPTY, hne] using h

theorem storeProp (c : data_to_word.config) (lim : Nat × Nat)
    (hh : mh = 2 * data_to_word.max_heap_limit (dimindex α) c - 1)
    (h : init_prop (is_gen_gc c.gc_kind) mh ds lim s) :
    init_store_ok c (fdomsub s.store Handler) s.memory s.mdomain s.code_buffer s.data_buffer := by
  obtain ⟨curr,other,base,len,hc,hn,ht,he,ho,_,hl,_,_,hg,hr,_,hs,hb,hbe,hd,hde,_,
    cb,db,_,_,_,_,_,eo,al,_,_,_,le,mem⟩ := h
  subst other
  have trig : (if is_gen_gc c.gc_kind then curr else word_add curr (word_mul bytes_in_word (n2w len))) =
      (match c.gc_kind with
       | .Generational _ => curr
       | _ => word_add curr (word_mul bytes_in_word (n2w len))) := by
    cases c.gc_kind <;> simp [is_gen_gc]
  rw [trig] at ht
  unfold word_mul at hl
  rw [BitVec.mul_comm] at hl
  refine ⟨len,curr,by omega,subLookup hg ?_,subLookup hr ?_,subLookup hs ?_,subLookup hc ?_,
    (subLookup ho ?_).trans (subLookup he ?_).symm,subLookup hn ?_,subLookup he ?_,
    subLookup ht ?_,subLookup hl ?_,subLookup hb ?_,subLookup hbe ?_,subLookup hd ?_,
    subLookup hde ?_,cb,db,?_,al⟩
  all_goals try exact fun h => by cases h
  rw [word_list_exists_ADD]
  exact mem

theorem lookupZeros (xs : List store_name) (u : store_name)
    (f : fmap store_name (word_loc α))
    (h : u ∈ xs ∨ FLOOKUP f u = some (Word (n2w 0))) :
    FLOOKUP (FUPDATE_LIST f (MAP (fun x => (x,Word (n2w 0))) xs)) u = some (Word (n2w 0)) := by
  induction xs generalizing f with
  | nil => exact h.resolve_left (by simp)
  | cons a xs ih =>
    apply ih
    by_cases ha : u = a
    · right
      simp [FLOOKUP,FUPDATE,ha]
    · simpa [FLOOKUP,FUPDATE,ha] using h

theorem zeroStore (c : data_to_word.config) (m : word α → word_loc α) :
    init_store_ok c
      (fdomsub (FUPDATE_LIST FEMPTY (MAP (fun x => (x,Word (n2w 0))) (CurrHeap :: stack_remove.store_list))) Handler)
      m EMPTY (⟨n2w 0,[],0⟩ : buffer α (Fin 8)) (⟨n2w 0,[],0⟩ : buffer α α) := by
  have e : fun2set (m, EMPTY) = EMPTY := by funext x; simp [fun2set,EMPTY]
  have z : word_list_exists (n2w 0) (0+0) (fun2set (m, EMPTY)) := by
    rw [e]
    refine ⟨[], EMPTY, EMPTY, ?_, rfl, rfl, rfl⟩
    constructor <;> funext x <;> simp [DISJOINT, INTER, UNION, EMPTY]
  have al : byte_aligned (n2w 0 : word α) := by
    simp [byte_aligned, aligned, align, word_slice, SLICE, MOD_2EXP, w2n, n2w]
  have l (u : store_name) (hu : u ∈ CurrHeap :: stack_remove.store_list) (hne : u ≠ Handler) :=
    subLookup (lookupZeros (α := α) _ u FEMPTY (.inl hu)) hne
  refine ⟨0,n2w 0,Nat.zero_le _,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,rfl,rfl,z,al⟩
  all_goals try simp only [word_add, word_mul, show (n2w 0 : word α) = 0 from rfl,
    BitVec.mul_zero, BitVec.add_zero]
  all_goals try split
  all_goals first
    | apply l
    | exact (l OtherHeap (by simp [stack_remove.store_list]) (by intro h; cases h)).trans
        (l EndOfHeap (by simp [stack_remove.store_list]) (by intro h; cases h)).symm
  all_goals simp [stack_remove.store_list]

theorem anyStore (c : data_to_word.config)
    (hh : mh = 2 * data_to_word.max_heap_limit (dimindex α) c - 1) :
    let r := make_init_any aw (is_gen_gc c.gc_kind) mh bm ds o jump off k code s
    init_store_ok c (fdomsub r.store Handler) r.memory r.mdomain r.code_buffer r.data_buffer := by
  unfold make_init_any
  split
  · exact zeroStore _ _
  · rename_i r he
    obtain ⟨lim,h⟩ := (optFacts _ _ _ _ _ _ _ _ _ _ _ r he).1
    exact storeProp _ _ r c lim hh h

theorem lastDrop {δ : Type} [Nonempty δ] (xs : List δ) (i : Nat) (h : xs.length = i+1) :
    xs.drop i = [LAST xs] := by
  induction i generalizing xs with
  | zero =>
    rcases xs with _ | ⟨x,_|⟨y,ys⟩⟩ <;> simp_all [LAST]
  | succ i ih =>
    rcases xs with _ | ⟨x,_|⟨y,ys⟩⟩ <;> simp_all [LAST]

theorem stateOK (r : stackSem.state α β γ) (dc : data_to_word.config)
    (p6 : List (Nat × stackLang.prog × metadata))
    (kkk : Nat) (t : List (word α)) (ac : asm.asm_config)
    (wo : Nat → (Nat × β) × List (Nat × Nat × wordLang.prog × metadata))
    (so : Nat → β × List (Nat × stackLang.prog × metadata) × List (word α))
    (he : make_init_opt aw gen mh bm ds o jump off k code s = some r)
    (hk : 4 < kkk) (hb : bm = n2w 4 :: t) (gd : good_dimindex α)
    (hw : asm.isa_bits ac = dimindex α)
    (hwc : ∀ n, let ((bm0,_),ps) := wo n
                EVERY (wordConvs.post_alloc_conventions (asm.isa_bits ac) kkk ∘ Prod.fst ∘ Prod.snd ∘ Prod.snd) ps ∧
                EVERY (wordConvs.flat_exp_conventions ∘ Prod.fst ∘ Prod.snd ∘ Prod.snd) ps ∧
                EVERY ((fun y => wordLang.raise_stub_location ≠ y) ∘ Prod.fst) ps ∧
                EVERY ((fun y => wordLang.store_consts_stub_location ≠ y) ∘ Prod.fst) ps ∧
                (n = 0 → bm0 = LENGTH bm))
    (hso : so = fun n =>
      let ((bm0,cfg),ps) := wo n
      let (qs,_,bs) := word_to_stack.compile_word_to_stack ac false kkk ps (.Nil,bm0)
      (cfg,qs,MAP n2w (append bs.1))) :
    word_to_stackProof.init_state_ok ac kkk
      (stack_allocProof.make_init dc (fromAList p6) so
        (make_init_any aw gen mh bm ds o jump off k code s)) wo := by
  obtain ⟨⟨lim,hp⟩,rb,space,_⟩ := optFacts _ _ _ _ _ _ _ _ _ _ _ _ he
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,handler,_,_,_,_,_,_,_,db,us,ut,regs,
    len,stack,_,_,last,sz,_⟩ := hp
  change r.bitmaps.length + ds + 1 < dimword α at len
  change r.stack.length = r.stack_space + 1 at sz
  have h8 : 8 ≤ dimindex α := by rcases gd with g | g <;> omega
  simp only [make_init_any, he, word_to_stackProof.init_state_ok, stack_allocProof.make_init]
  refine ⟨hk,gd,hw,h8,by simp [K],ut,by simp [K],data_to_word_gcProof.gc_fun_ok_word_gc_fun dc,
    by omega,regs,by omega,?_,stack,?_,?_,?_,hso,?_⟩
  · rw [rb,hb]
    exact ⟨t,rfl⟩
  · rw [lastDrop _ _ sz,last]
    rfl
  · rw [handler]
    simp
  · rw [db,space]
    exact len
  · intro n
    have h := hwc n
    simp only [everyMem, Function.comp_apply, hw, LENGTH] at h
    rw [rb]
    exact ⟨h.1,h.2.1,fun v hv => ⟨Ne.symm (h.2.2.1 v hv),Ne.symm (h.2.2.2.1 v hv)⟩,
      h.2.2.2.2⟩

end Aux.M20PartM
