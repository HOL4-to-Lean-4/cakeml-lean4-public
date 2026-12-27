import CakeML.Aux.M20PartM.Programs

noncomputable section
namespace Aux.M20PartM
open Classical HOL stackProps stack_to_lab
open misc (tlookup good_dimindex)
open stackLang (prog gc_stub_location)
open sptree (lookup domain fromAList)
open backend_common (metadata stack_num_stubs)
open bvl_to_bvi (InitGlobals_location)
open asm (arch_width arch_width_bits)
open stack_removeProof (make_init_opt make_init_any)
open stackSem (semantics)
open ffi (Fail)
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000
variable {α β γ : Type}

abbrev Oracle (α β : Type) := Nat → β × Program × List (word α)

def firstOracle (o : Oracle α β) : Oracle α β :=
  PAIR_MAP I (PAIR_MAP (MAP stack_alloc.prog_comp) I) ∘ o

def secondOracle (aw : arch_width) (j : Prop) (off : Int × Int) (k : Nat) (o : Oracle α β) :
    Oracle α β :=
  PAIR_MAP I (PAIR_MAP (MAP (stack_remove.prog_comp aw j off k)) I) ∘ firstOracle o

def lastOracle (aw : arch_width) (j : Prop) (off : Int × Int) (k : Nat) (f : spt Nat)
    (o : Oracle α β) : Oracle α β :=
  PAIR_MAP I (PAIR_MAP (stack_names.compile f) I) ∘ secondOracle aw j off k o

variable (aw : arch_width) (dc : data_to_word.config) (gen j : Prop) (off : Int × Int)
    (mh k : Nat) (f : spt Nat) (ps : Program) (o : Oracle α β)
    (bm : List (word α)) (ds : Nat)

def firstCode := stack_alloc.compile aw dc (stack_rawcall.compile ps)
def secondCode := stack_remove.compile aw j off gen mh k InitGlobals_location (firstCode aw dc ps)
def lastCode := stack_names.compile f (secondCode aw dc gen j off mh k ps)


theorem allocSem (s r : stackSem.state α β γ)
    (he : make_init_opt aw gen mh bm ds (firstOracle o) j off k (fromAList (firstCode aw dc ps)) s =
      some r) (hw : arch_width_bits aw = dimindex α)
    (h : ready k ps) (ho : ∀ n, ready k (o n).2.1)
    (ne : semantics InitGlobals_location (stack_allocProof.make_init dc (fromAList ps) o r) ≠ Fail) :
    semantics InitGlobals_location r =
      semantics InitGlobals_location (stack_allocProof.make_init dc (fromAList ps) o r) := by
  obtain ⟨⟨lim,hp⟩,_,space,code,oracle,noalloc⟩ := optFacts _ _ _ _ _ _ _ _ _ _ _ _ he
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,db,us,ut,_,len,_,_,_,_,_,sl,_⟩ := hp
  have raw := stack_rawcallProof.compile_semantics ps
    (stack_allocProof.make_init dc (fromAList ps) o r) InitGlobals_location
    ⟨h.1,by simp [stack_allocProof.make_init,K],rfl,ne⟩
  rw [← raw]
  have hr := rawReady k ps h
  apply stack_allocProof.make_init_semantics (stack_rawcall.compile ps) o r aw dc
  refine ⟨?_,?_,us,ut,noalloc,code,oracle,?_,sl,hr.1,hw,?_⟩
  · intro i v hv
    obtain ⟨h1,h2⟩ := (everyMem ..).mp hr.2.1 _ (lookupMem hv)
    change stack_num_stubs ≤ i at h1
    exact ⟨by unfold gc_stub_location stack_num_stubs at *; omega,h2⟩
  · intro n i p md hmem
    obtain ⟨h1,h2⟩ := (everyMem ..).mp (ho n).2.1 _ hmem
    change stack_num_stubs ≤ i at h1
    exact ⟨by unfold gc_stub_location stack_num_stubs at *; omega,h2⟩
  · rw [db,space]
    change LENGTH r.bitmaps + 0 + ds < dimword α - 1
    omega
  · exact fun hf => ne (raw.symm.trans hf)

theorem discharge (s : stackSem.state α β γ)
    (hw : arch_width_bits aw = dimindex α)
    (h : ready k ps) (ho : ∀ n, ready k (o n).2.1)
    (hk : 10 ≤ k) (heap : stack_remove.max_stack_alloc ≤ mh)
    (b : BIJ (tlookup f) UNIV UNIV)
    (save : EVERY (fun i => IN (tlookup f (i+k-2)) s.ffi_save_regs) [2,3,4])
    (ns : s.use_stack ≠ true) (nt : s.use_store ≠ true) (na : s.use_alloc ≠ true) :
    stack_removeProof.discharge_these aw j off gen mh k InitGlobals_location (firstOracle o)
      (firstCode aw dc ps) (stack_namesProof.make_init f (fromAList (secondCode aw dc gen j off mh k ps))
        (secondOracle aw j off k o) s) := by
  refine ⟨hw,regBounds aw dc k _ hk (rawReady _ _ h),?_,rfl,rfl,by omega,?_,saved k b save,ns,nt,na,heap⟩
  · intro n i p md hm
    apply (everyMem ..).mp (regBounds aw dc k _ hk (ho n)) (i,p,md)
    exact List.mem_append_right _ hm
  · change domain (fromAList (secondCode aw dc gen j off mh k ps)) 1
    rw [domains]
    simp [LIST_TO_SET,secondCode,stack_remove.compile,stack_remove.init_stubs,MAP]

theorem chain (s : stackSem.state α β γ)
    (hw : arch_width_bits aw = dimindex α)
    (h : ready k ps) (ho : ∀ n, ready k (o n).2.1)
    (hk : 10 ≤ k) (heap : stack_remove.max_stack_alloc ≤ mh)
    (b : BIJ (tlookup f) UNIV UNIV)
    (save : EVERY (fun i => IN (tlookup f (i+k-2)) s.ffi_save_regs) [2,3,4])
    (ns : s.use_stack ≠ true) (nt : s.use_store ≠ true) (na : s.use_alloc ≠ true)
    (sc : s.code = fromAList (lastCode aw dc gen j off mh k f ps))
    (so : s.compile_oracle = lastOracle aw j off k f o)
    (distinctCode : ALL_DISTINCT (MAP Prod.fst (secondCode aw dc gen j off mh k ps)))
    (mem : stack_removeProof.propagate_these
      (stack_namesProof.make_init f (fromAList (secondCode aw dc gen j off mh k ps))
        (secondOracle aw j off k o) s) bm ds) :
    let s2 := stack_namesProof.make_init f (fromAList (secondCode aw dc gen j off mh k ps))
      (secondOracle aw j off k o) s
    let s1 := make_init_any aw gen mh bm ds (firstOracle o) j off k (fromAList (firstCode aw dc ps)) s2
    let src := stack_allocProof.make_init dc (fromAList ps) o s1
    make_init_opt aw gen mh bm ds (firstOracle o) j off k (fromAList (firstCode aw dc ps)) s2 ≠ none ∧
    (semantics InitGlobals_location src ≠ Fail → semantics 0 s = semantics InitGlobals_location src) := by
  let s2 := stack_namesProof.make_init f (fromAList (secondCode aw dc gen j off mh k ps))
    (secondOracle aw j off k o) s
  have names : semantics 0 s = semantics 0 s2 :=
    stack_namesProof.make_init_semantics _ _ _ _ _ ⟨na,nt,ns,b,distinctCode,sc,so⟩
  have d := discharge aw dc gen j off mh k f ps o s hw h ho hk heap b save ns nt na
  obtain ⟨r,he,sem⟩ := stack_removeProof.make_init_semantics _ _ _ _ _ _ _ _ _ _ _ _ ⟨d,mem⟩
  simp only [make_init_any, he, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
  intro ne
  have a := allocSem aw dc gen j off mh k ps o bm ds s2 r he hw h ho ne
  exact names.trans ((sem (fun hf => ne (a.symm.trans hf))).trans a)

end Aux.M20PartM
