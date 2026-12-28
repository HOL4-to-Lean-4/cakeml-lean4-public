import CakeML.Aux.M19PartE.Tag
import CakeML.Aux.M19PartE.Main

open Classical HOL wordSem wordLang
open sptree (lookup inter toAList fromList)
open dataSem (v do_app size_of_stack size_of_heap_args size_of_heap no_thunks_in_refs small_num)
open closLang (BlockOp FromList ListAppend)
open semanticPrimitives (Rval)
open data_to_word (config adjust_var encode_header list_Seq FromList1_location FromList1_code
  FromList_location FromList_code Append_location Append_code AppendMainLoop_location AppendMainLoop_code
  AppendLenLoop_location AppendLenLoop_code)
open data_to_word_gcProof
open data_to_word_memoryProof
open data_to_word_assign_commonProof (is_env memory_rel_len_size)
open backendProps (option_le option_le_trans option_le_refl)
open backend_common (is_exn_tag)
open asm (arch_width_bits)
open misc (good_dimindex)
open stackLang (Globals NextFree HeapLength CurrHeap)
namespace Aux.M19PartE
noncomputable section
variable {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi]
  {c : config} {t : state α γ ffi} {s s1 s2 : dataSem.state γ ffi} {l1 l2 r1 r2 tag n : Nat}
  {locs : List (Nat × Nat)} {vals xs : List v} {z lv : v} {w : word α}

def saved (s s2 : dataSem.state γ ffi) : Prop :=
  s2.ffi = s.ffi ∧ s2.arch_width = s.arch_width ∧ s2.handler = s.handler ∧
  s2.code = s.code ∧ s2.compile = s.compile ∧ s2.compile_oracle = s.compile_oracle ∧
  s2.stack_frame_sizes = s.stack_frame_sizes ∧ s2.limits = s.limits ∧
  s2.refs = s.refs ∧ s2.global = s.global ∧ s2.space = 0 ∧ IS_SOME s2.tstamps

def back (s s2 : dataSem.state γ ffi) (k : Nat) :=
  {s2 with locals := LN, locals_size := some 0, stack := s.stack, clock := k}

def rest (s : dataSem.state γ ffi) (t : state α γ ffi) :=
  (the_global s.global,FAPPLY t.store Globals)::flat s.stack t.stack

def finish (t : state α γ ffi) (st : fmap stackLang.store_name (word_loc α))
    (m : word α → word_loc α) (sm : Option Nat) (k : Nat) :=
  {t with locals := LN, locals_size := some 0, store := st, memory := m, stack_max := sm, clock := k}

theorem emptyLocals (s : dataSem.state γ ffi) (l : spt (word_loc α)) :
    join_env (LN : spt v) (toAList (inter l (adjust_set (LN : spt v)))) = [] := by
  rw [adjust_set_LN]
  cases l <;> rfl

theorem lowStack (a b m : Option Nat) (h : option_le (OPTION_MAP2 HAdd.hAdd a b) m) :
    option_le (OPTION_MAP2 HAdd.hAdd a (some 0)) m := by
  cases a <;> cases b <;> cases m <;> simp_all [OPTION_MAP2,option_le] <;> omega

theorem doneRel {u : word_loc α} {m : word α → word_loc α} {sm : Option Nat} {k : Nat}
    {st : fmap stackLang.store_name (word_loc α)}
    (hs : state_rel c l1 l2 s t none locs) (hd : saved s s2)
    (hsx : option_le t.stack_max sm) (hsm : option_le sm s2.stack_max)
    (hst : st = t.store ∨ ∃ b, st = FUPDATE t.store (NextFree,Word b))
    (hm : memory_rel c t.be (THE s2.tstamps) s.refs 0 st m t.mdomain ((z,u)::rest s t)) :
    state_rel c r1 r2 (back s s2 k) (finish t st m sm k) (some [(z,u)]) locs := by
  obtain ⟨a,b,c1,e,f,g,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,_⟩ := hs
  obtain ⟨e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12⟩ := hd
  unfold back finish state_rel
  simp only [e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11]
  have ho : code_oracle_rel c s.compile s.compile_oracle st t.compile t.compile_oracle t.code_buffer t.data_buffer ∧
      EVERY (fun i => IN i (FDOM st)) [Globals] ∧ FLOOKUP st HeapLength = FLOOKUP t.store HeapLength ∧
      FAPPLY st Globals = FAPPLY t.store Globals := by
    rcases hst with rfl | ⟨bb,rfl⟩
    · exact ⟨h1,h5,rfl,rfl⟩
    · rw [code_oracle_rel_NextFree]
      refine ⟨h1,?_,?_,?_⟩ <;> simp [EVERY,IN,FDOM,FUPDATE,FLOOKUP,FAPPLY] at h5 ⊢ <;> exact h5
  rw [ho.2.2.1,ho.2.2.2]
  refine ⟨a,trivial,c1,e,f,g,ho.1,h2,h3,e12,ho.2.1,by simp,?_,h8,h9,
    option_le_trans _ _ _ ⟨lowStack _ _ _ h10,hsx⟩,hsm,h12,trivial,h14,?_⟩
  · simp [lookup,IS_SOME]
  · rw [emptyLocals s]
    exact hm

theorem getStub (h : state_rel c l1 l2 s t none locs) {i a : Nat} {p : prog}
    (hm : (i,a,p) ∈ data_to_word.stubs c) :
    ∃ md, lookup i t.code = some (a,p,md) := by
  have he := h.2.2.2.2.2.1.2.1
  have aux {δ : Type} {f : δ → Prop} {x : δ} {xs : List δ} (h : EVERY f xs) (hx : x ∈ xs) : f x := by
    induction xs with
    | nil => contradiction
    | cons y ys ih =>
      rw [EVERY] at h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h.1
      · exact ih h.2 hx
  unfold data_to_word.stubs_md at he
  have hx := aux he (List.mem_map_of_mem hm)
  exact ⟨_,hx⟩

theorem stubsFrom (h : state_rel c l1 l2 s t none locs) :
    (∃ md, lookup FromList_location t.code = some (4,FromList_code c,md)) ∧
    (∃ md, lookup FromList1_location t.code = some (6,FromList1_code c,md)) := by
  exact ⟨getStub h (.head _),getStub h (.tail _ (.head _))⟩

theorem stubsAppend (h : state_rel c l1 l2 s t none locs) :
    (∃ md, lookup Append_location t.code = some (3,Append_code c,md)) ∧
    (∃ md, lookup AppendMainLoop_location t.code = some (6,AppendMainLoop_code c,md)) ∧
    (∃ md, lookup AppendLenLoop_location t.code = some (3,AppendLenLoop_code c,md)) := by
  refine ⟨getStub h ?_,getStub h ?_,getStub h ?_⟩ <;>
    unfold data_to_word.stubs <;> repeat first | exact List.Mem.head _ | apply List.Mem.tail

theorem popped (hp : dataSem.pop_env s = some s1) (henv : is_env (HD s.stack)) :
    ∃ ss env stk, s.stack = dataSem.stack.Env ss env :: stk ∧
      s1 = {s with locals := env, locals_size := ss, stack := stk} := by
  unfold dataSem.pop_env at hp
  split at hp <;> try contradiction
  rename_i f stk hf
  rw [hf] at henv
  obtain ⟨ss,env,he⟩ := henv
  change f = _ at he
  subst f
  exact ⟨ss,env,stk,hf,(Option.some.inj hp).symm⟩

theorem toRest (h : state_rel c l1 l2 s t none locs) :
    memory_rel c t.be (THE s.tstamps) s.refs s.space t.store t.memory t.mdomain (rest s t) :=
  memory_rel_drop _ _ _ _ _ _ _ _ _ _ (memRoot h)

theorem varRest {i : Nat} (h : state_rel c l1 l2 s t none locs) (hv : dataSem.get_var i s.locals = some z) :
    ∃ u, get_var (adjust_var i) t = some u ∧
      memory_rel c t.be (THE s.tstamps) s.refs s.space t.store t.memory t.mdomain ((z,u)::rest s t) := by
  obtain ⟨u,hu⟩ := state_rel_get_var_IMP _ _ _ _ _ _ _ _ _ h hv
  have hm := memory_rel_get_var_IMP _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨memRoot h,hv,hu⟩
  refine ⟨u,hu,memory_rel_rearrange _ _ _ _ _ _ _ _ _ _ ?_ hm⟩
  intro x hx
  simp [MEM,rest,APPEND] at hx ⊢
  grind

theorem sizes (h : state_rel c l1 l2 s t none locs) :
    stack_size t.stack = size_of_stack s.stack ∧ option_le t.stack_max s.stack_max ∧
    t.stack_size = s.stack_frame_sizes ∧ t.locals_size = s.locals_size ∧
    option_le (OPTION_MAP2 HAdd.hAdd (stack_size t.stack) t.locals_size) t.stack_max := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,h1,_,h2,h3,h4,h5,_⟩ := h
  exact ⟨stack_rel_IMP_size_of_stack _ _ h1,h3,h4,h5,h2⟩

theorem arch (h : state_rel c l1 l2 s t none locs) :
    s.limits.length_limit = c.len_size ∧ s.limits.arch_64_bit = (dimindex α = 64) ∧
    dataSem.arch_size s.limits = dimindex α := by
  have hg := good h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hi,_⟩ := h
  refine ⟨hi.2.1,hi.2.2.1,?_⟩
  unfold dataSem.arch_size
  rcases hg with hg|hg <;> simp [hi.2.2.1,hg]

theorem smallNat (hg : good_dimindex α) :
    data_to_word.small_int (dimindex α) (int_of_num n) ↔ n < dimword α / 4 := by
  unfold data_to_word.small_int dimword
  simp only [int_of_num,Int.ofNat_eq_coe]
  omega

theorem smallArch (h : state_rel c l1 l2 s t none locs) :
    small_num s.limits.arch_64_bit (int_of_num n) ↔ n < dimword α / 4 := by
  have ha := (arch h).2.1
  rcases good h with hg|hg <;>
    simp only [small_num,ha,hg,dimword,show int_exp (int_of_num 2) 62 = 4611686018427387904 by rfl,
      show int_exp (int_of_num 2) 30 = 1073741824 by rfl] <;>
    simp [int_of_num] <;> omega

theorem smallReg {i : Nat} (h : state_rel c l1 l2 s t none locs)
    (hv : dataSem.get_var i s.locals = some (v.Number (int_of_num n))) (hn : n < dimword α/4) :
    get_var (adjust_var i) t = some (Word (n2w (2*n))) := by
  obtain ⟨_,hw⟩ := data_to_word_assign_commonProof.state_rel_get_var_Number_IMP (δ := Unit)
    _ _ _ _ _ _ _ _ _ ⟨h,hv,(smallNat (good h)).mpr hn⟩
  rw [Smallnum_i2w] at hw
  change get_var _ _ = some (Word (i2w (Int.ofNat (2*n)))) at hw
  rw [i2nat] at hw
  exact hw

theorem dataCons {i : Nat} {l : List Nat} {d : spt v} :
    dataSem.get_vars (i::l) d = some (z::vals) ↔
      dataSem.get_var i d = some z ∧ dataSem.get_vars l d = some vals := by
  rw [dataSem.get_vars]
  cases dataSem.get_var i d <;> cases dataSem.get_vars l d <;> simp

def names3 := fromList [(),(),()]

theorem cutThree {x y z : v} (hv : dataSem.get_vars [0,1,2] s.locals = some [x,y,z]) :
    ∃ env, dataSem.cut_env names3 s.locals = some env ∧ dataSem.get_vars [0,1,2] env = some [x,y,z] := by
  simp only [dataCons,dataSem.get_var,dataSem.get_vars.eq_1] at hv
  have hi (i : Nat) : IN i (sptree.domain names3) ↔ i = 0 ∨ i = 1 ∨ i = 2 := by
    rw [← IS_SOME_lookup_domain]
    simp [names3,fromList,Aux.lookup_insert]
    by_cases h2 : i = 2 <;> by_cases h1 : i = 1 <;> by_cases h0 : i = 0 <;>
      simp [h2,h1,h0,IS_SOME,lookup]
  have hsub : SUBSET (sptree.domain names3) (sptree.domain s.locals) := by
    intro i h
    rw [← show IN i (sptree.domain s.locals) = sptree.domain s.locals i from rfl,← IS_SOME_lookup_domain]
    rcases (hi i).mp h with rfl|rfl|rfl <;> simp [hv,IS_SOME]
  have he : dataSem.cut_env names3 s.locals = some (sptree.mk_wf (inter s.locals names3)) := by
    rw [dataSem.cut_env,if_pos hsub]
  refine ⟨_,he,?_⟩
  simp only [dataCons,dataSem.get_var, dataSem.get_vars.eq_1]
  rw [cut_env_IMP_lookup_EQ _ _ _ 0 ⟨he,(hi _).mpr (by simp)⟩,
      cut_env_IMP_lookup_EQ _ _ _ 1 ⟨he,(hi _).mpr (by simp)⟩,
      cut_env_IMP_lookup_EQ _ _ _ 2 ⟨he,(hi _).mpr (by simp)⟩]
  exact hv

end
end Aux.M19PartE
