import CakeML.Compiler.Backend.Proofs.DataToWordSyntaxProof
import CakeML.Aux.M19PartD.InstallData

noncomputable section
open Classical HOL
open data_to_word (config adjust_var)
open data_to_word_gcProof data_to_word_memoryProof
open data_to_word_assign_commonProof
open dataSem (v)
open wordSem (word_loc Word)
open backendProps (option_le)
open sptree (lookup insert)
namespace Aux.M19PartD

variable {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi]
  {c : config} {l1 l2 : Nat} {s : dataSem.state γ ffi} {t : wordSem.state α γ ffi}
  {locs : List (Nat × Nat)}

open asm (arch_width_bits arch_shift arch_bytes)
open wordSem (evaluate word_exp get_var set_var)
open data_to_word (real_addr shift_length adjust_sets)
open mlstring (mlstring mlit)
open ffi (ffi_state call_FFI ExtCall FFI_return FFI_final)
open closLang (FFI)
open semanticPrimitives (Rval Rerr Rabort Rffi_error)

open data_to_word (InstallData_code InstallData_location Install_code Install_location list_Seq)
open data_to_word_assign_miscProof (w2w_upper)
open backend_common (nil_tag cons_tag)
open misc (fromList2 good_dimindex)

open backend_common (metadata bytes_to_mlstring data_num_stubs)
open data_to_word (compile_part stubs_md stubs)
open misc (shift_seq)
open stackLang (BitmapBuffer BitmapBufferEnd CodeBuffer CodeBufferEnd)
open wordSem (Loc)

abbrev Parts := List (Nat × Nat × dataLang.prog × metadata)
abbrev Output := List (Nat × Nat × wordLang.prog × metadata)

theorem stub_bound (c : config) {n : Nat} (hn : IN n (LIST_TO_SET (MAP Prod.fst (stubs_md c)))) :
    n < data_num_stubs := by
  apply data_to_word_syntaxProof.MAP_FST_stubs_bound _ c
  simpa [IN,LIST_TO_SET,stubs_md,MAP,List.map_map,Function.comp_def] using hn

theorem stub_lookups {a : spt (Nat × dataLang.prog × metadata)}
    {b : spt (Nat × wordLang.prog × metadata)} (hr : code_rel c a b) :
    (∃ md, lookup InstallData_location b = some (4,InstallData_code c,md)) ∧
    (∃ md, lookup Install_location b = some (3,Install_code c,md)) := by
  have h := hr.2.1
  exact ⟨⟨_,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,⟨_,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩⟩

theorem prog_lookup (c : config) (ps : Parts) (n : Nat) :
    lookup n (sptree.fromAList (ps.map (compile_part c))) =
      (lookup n (sptree.fromAList ps)).map (fun x => (compile_part c (n,x)).2) := by
  rw [Aux.lookup_fromAList,Aux.lookup_fromAList]
  induction ps with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨k,a,p,md⟩
    simp only [List.map_cons,compile_part,ALOOKUP]
    split
    · subst k; rfl
    · exact ih

theorem prog_min {ps : Parts} {n : Nat} {x : Nat × dataLang.prog × metadata}
    (hs : EVERY (fun p => data_num_stubs ≤ p.1) ps)
    (hl : lookup n (sptree.fromAList ps) = some x) : data_num_stubs ≤ n := by
  rw [Aux.lookup_fromAList] at hl
  induction ps with
  | nil => contradiction
  | cons p ps ih =>
    rcases p with ⟨k,y⟩
    rw [ALOOKUP] at hl
    split at hl
    · subst k; exact hs.1
    · exact ih hs.2 hl

theorem dom_union {β : Type} (a b : spt β) (n : Nat) :
    sptree.domain (sptree.union a b) n ↔ sptree.domain a n ∨ sptree.domain b n := by
  simp only [Aux.domain_iff,Aux.lookup_union]
  cases lookup n a <;> simp

theorem code_add {a : spt (Nat × dataLang.prog × metadata)}
    {b : spt (Nat × wordLang.prog × metadata)} (hr : code_rel c a b)
    (ps : Parts) (hs : EVERY (fun p => data_num_stubs ≤ p.1) ps) :
    code_rel c (sptree.union a (sptree.fromAList ps))
      (sptree.union b (sptree.fromAList (ps.map (compile_part c)))) := by
  refine ⟨?_,?_,?_⟩
  · funext n
    apply propext
    have hd : sptree.domain (sptree.fromAList (ps.map (compile_part c))) n ↔
        sptree.domain (sptree.fromAList ps) n := by
      simp only [Aux.domain_iff,prog_lookup]
      cases lookup n (sptree.fromAList ps) <;> simp
    rw [dom_union,hr.1,hd]
    unfold UNION
    rw [dom_union]
    exact or_assoc.trans (or_congr_right or_comm) |>.trans or_assoc.symm
  · have h := hr.2.1
    generalize stubs_md c = ls at h ⊢
    induction ls with
    | nil => trivial
    | cons x xs ih =>
      rcases x with ⟨k,x⟩
      have e : lookup k b = some x := h.1
      exact ⟨by dsimp only; rw [Aux.lookup_union,e],ih h.2⟩
  · intro n ar p md hl
    rw [Aux.lookup_union] at hl
    rw [Aux.lookup_union,prog_lookup]
    cases e : lookup n a with
    | some x =>
      rw [e] at hl
      cases Option.some.inj hl
      rw [hr.2.2 _ _ _ _ e]
    | none =>
      rw [e] at hl
      change lookup n (sptree.fromAList ps) = some _ at hl
      have he : lookup n b = none := by
        cases eb : lookup n b with
        | none => rfl
        | some x =>
          have hd := (Aux.domain_iff b n).mpr ⟨x,eb⟩
          rw [hr.1] at hd
          cases hd with
          | inl h => simp [Aux.domain_iff,e] at h
          | inr h => exact (Nat.not_lt.mpr (prog_min hs hl) (stub_bound c h)).elim
      rw [he,hl]
      rfl

def data_new (s : dataSem.state γ ffi) (ps : Parts) :=
  {s with stack_max := none, stack_frame_sizes := LN, safe_for_space := False
          code := sptree.union s.code (sptree.fromAList ps)
          compile_oracle := shift_seq 1 s.compile_oracle
          ptr_eq_oracle := shift_seq 1 s.ptr_eq_oracle}

def dataEnd (t : wordSem.state α γ ffi) (d : Nat) :=
  word_add t.data_buffer.position (word_mul bytes_in_word (n2w d))
def codeEnd (t : wordSem.state α γ ffi) (b : Nat) :=
  word_add t.code_buffer.position (n2w b)
def updated (t : wordSem.state α γ ffi) (b d : Nat) :=
  FUPDATE (FUPDATE t.store (BitmapBuffer,Word (dataEnd t d))) (CodeBuffer,Word (codeEnd t b))

def word_new (t : wordSem.state α γ ffi) (ps : Output) (b d : Nat) :=
  {t with stack_max := none, stack_size := LN, fp_regs := FEMPTY
          store := updated t b d
          code := sptree.union t.code (sptree.fromAList ps)
          code_buffer := {position := codeEnd t b, buffer := [], space_left := t.code_buffer.space_left - b}
          data_buffer := {position := dataEnd t d, buffer := [], space_left := t.data_buffer.space_left - d}
          compile_oracle := shift_seq 1 t.compile_oracle
          ptr_eq_oracle := t.ptr_eq_oracle.map (shift_seq 1)}

omit [Nonempty α] in
theorem end_add (a : word α) {m n : Nat} (h : n ≤ m) :
    word_add (word_add a (n2w n)) (n2w (m-n)) = word_add a (n2w m) := by
  rw [word_add,word_add,Aux.n2w_add',Nat.add_sub_of_le h]

omit [Nonempty α] in
theorem end_mul (a k : word α) {m n : Nat} (h : n ≤ m) :
    word_add (word_add a (word_mul k (n2w n))) (word_mul k (n2w (m-n))) =
      word_add a (word_mul k (n2w m)) := by
  simp only [word_add,word_mul,n2w,BitVec.add_assoc,← BitVec.mul_add,← BitVec.ofNat_add,Nat.add_sub_of_le h]

omit [Nonempty γ] [Nonempty ffi] [Nonempty α] in
theorem installed (hr : state_rel c l1 l2 s t none locs)
    {b d : Nat} (hb : b ≤ t.code_buffer.space_left) (hd : d ≤ t.data_buffer.space_left)
    (ps : Parts) (hp : (s.compile_oracle 0).2 = ps)
    (perm : Nat → Nat → Nat) :
    state_rel c l1 l2 (data_new s ps)
      {word_new t (ps.map (compile_part c)) b d with permute := perm} none locs := by
  rcases hr with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21⟩
  rcases h7 with ⟨_,_,co,ce,bo,be,comp,orcl,low⟩
  have l := low 0
  rw [hp] at l
  refine ⟨h1,h2,h3,h4,h5,code_add h6 _ l,?_,h8,h9,h10,?_,h12,h13,h14,h15,
    ?_,?_,rfl,h19,?_,?_⟩
  · refine ⟨rfl,rfl,?_,?_,?_,?_,comp,?_,fun i => low (i+1)⟩
    · simp [word_new,updated,FLOOKUP,FUPDATE]
    · simp [word_new,updated,FLOOKUP,FUPDATE,codeEnd,end_add _ hb] at ce ⊢
      exact ce
    · simp [word_new,updated,FLOOKUP,FUPDATE]
    · simp [word_new,updated,FLOOKUP,FUPDATE,dataEnd,end_mul _ _ hd] at be ⊢
      exact be
    · dsimp only [word_new,data_new]
      rw [orcl]
      rfl
  · simpa [word_new,updated,IN,FDOM,FUPDATE,EVERY] using h11
  · simp [word_new,option_le]
  · trivial
  · simpa [word_new,updated,FLOOKUP,FUPDATE,data_new] using h20
  · simpa [word_new,data_new,updated,FAPPLY,FUPDATE,FLOOKUP,heap_in_memory_store,IN,FDOM] using h21

omit [Nonempty γ] [Nonempty ffi] in
theorem install_args {vs : List v} {r : v} {s' : dataSem.state γ ffi}
    (ha : dataSem.do_app closLang.Install vs s = Rval (r,s')) :
    ∃ x y bytes ws cfg k rest ps,
      vs = [x,y,.Number (int_of_num (LENGTH (ws : List word64)))] ∧
      dataSem.v_to_mlstring s.refs x = some bytes ∧ dataSem.v_to_words y = some ws ∧
      s.compile_oracle 0 = (cfg,(k,rest)::ps) ∧
      s.compile cfg ((k,rest)::ps) = some (bytes,ws,(shift_seq 1 s.compile_oracle 0).1) ∧
      r = .CodePtr k ∧ s' = data_new s ((k,rest)::ps) := by
  rw [dataSem.do_app,if_pos rfl] at ha
  let u := {s with stack_max := none, stack_frame_sizes := LN}
  change dataSem.do_install vs u = _ at ha
  unfold dataSem.do_install at ha
  repeat' first | contradiction | split at ha
  all_goals try dsimp only at ha
  all_goals try split at ha
  all_goals try contradiction
  injection ha with he
  obtain ⟨hv,hs⟩ := Prod.mk.inj he
  subst r s'
  rename_i hxy hz _ cfg progs ho _ _ ps _ _ _ _ _ _ _ k rest heq htest
  obtain ⟨hcomp,hps⟩ := Prod.mk.inj heq
  subst progs
  obtain ⟨rfl,rfl,hcfg⟩ := htest
  rw [← hcfg] at hcomp
  rw [not_not] at hz
  rw [hz]
  exact ⟨_,_,_,_,_,_,_,_,rfl,(Prod.mk.inj hxy).1,(Prod.mk.inj hxy).2,ho,hcomp,rfl,rfl⟩

omit [Nonempty α] [Nonempty γ] [Nonempty ffi] in
theorem compile_ok (hr : state_rel c l1 l2 s t none locs)
    (hbytes : ∀ x y, (bytes_to_mlstring x = bytes_to_mlstring y) = (x = y))
    (hwords : ∀ xs : List (word α), good_dimindex α → MAP w2w_upper (MAP wordSem.upper_w2w xs) = xs)
    {cfg : γ} {ps : Parts} {bs : List word8} {ws : List word64}
    (ho : s.compile_oracle 0 = (cfg,ps))
    (hcomp : s.compile cfg ps = some (bytes_to_mlstring bs,ws,(shift_seq 1 s.compile_oracle 0).1)) :
    t.compile_oracle 0 = (cfg,ps.map (compile_part c)) ∧
    t.compile cfg (ps.map (compile_part c)) =
      some (bs,ws.map w2w_upper,(shift_seq 1 t.compile_oracle 0).1) := by
  obtain ⟨_,_,_,_,_,_,comp,orcl,_⟩ := hr.2.2.2.2.2.2.1
  constructor
  · rw [orcl]
    simp [ho,PAIR_MAP,I,MAP]
  · have e : OPTION_MAP (PAIR_MAP bytes_to_mlstring (PAIR_MAP (MAP wordSem.upper_w2w) I))
        (t.compile cfg (ps.map (compile_part c))) = some (bytes_to_mlstring bs,ws,(shift_seq 1 s.compile_oracle 0).1) := by
      rw [comp] at hcomp
      exact hcomp
    cases he : t.compile cfg (ps.map (compile_part c)) with
    | none => rw [he] at e; contradiction
    | some x =>
      rcases x with ⟨bs',ws',cfg'⟩
      rw [he] at e
      simp only [OPTION_MAP,PAIR_MAP,I,Option.some.injEq,Prod.mk.injEq,hbytes] at e
      obtain ⟨rfl,rfl,rfl⟩ := e
      rw [orcl]
      have hw := hwords ws' hr.2.2.2.2.2.2.2.1
      unfold MAP at hw
      simp only [MAP,hw,shift_seq,Function.comp_apply,PAIR_MAP,I]

theorem three {args : List Nat} {x y z : v} (h : state_rel c l1 l2 s t none locs)
    (hv : dataSem.get_vars args s.locals = some [x,y,z]) :
    ∃ a b k u w i, args = [a,b,k] ∧ get_var (adjust_var a) t = some u ∧
      get_var (adjust_var b) t = some w ∧ get_var (adjust_var k) t = some i ∧
      memory_rel c t.be (THE s.tstamps) s.refs s.space t.store t.memory t.mdomain
        ((x,u) :: (y,w) :: (z,i) :: roots s t) := by
  have triple {β : Type} (xs : List β) (e : xs.length = 3) : ∃ a b c, xs = [a,b,c] := by
    match xs with
    | [a,b,c] => exact ⟨a,b,c,rfl⟩
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at e
  obtain ⟨a,b,k,rfl⟩ := triple args (get_vars_IMP_LENGTH _ _ _ hv)
  obtain ⟨ws,hw,len⟩ := state_rel_get_vars_IMP _ _ _ _ _ _ _ _ h hv
  obtain ⟨u,w,i,rfl⟩ := triple ws len.symm
  obtain ⟨hu,hw',hi⟩ := get_vars_3_IMP _ _ _ _ _ _ _ hw
  refine ⟨a,b,k,u,w,i,rfl,hu,hw',hi,?_⟩
  have hm := memory_rel_get_vars_IMP_lemma c t.be (THE s.tstamps) s.refs s.space t.store t.memory t.mdomain s.locals t
    ((the_global s.global, FAPPLY t.store stackLang.Globals) :: flat s.stack t.stack) _ _ _ ⟨mem h,hv,hw⟩
  simpa only [APPEND, ZIP, List.cons_append, List.nil_append, roots, join_env_locals] using hm

theorem get_string {x : v} {refs : spt (bvlSem.ref v)} {str : mlstring}
    (h : dataSem.v_to_mlstring refs x = some str) :
    ∃ b p bs, x = .RefPtr b p ∧ lookup p refs = some (bvlSem.ByteArray True bs) ∧ str = bytes_to_mlstring bs := by
  unfold dataSem.v_to_mlstring at h
  repeat' first | contradiction | split at h
  rename_i e ht
  have hb := propext (iff_true_intro ht)
  rw [hb] at e
  exact ⟨_,_,_,rfl,e,(Option.some.inj h).symm⟩

end Aux.M19PartD
