import CakeML.Aux.M19PartD.Preflight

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

open wordSem (NotEnoughSpace)
open wordLang (prog)
open data_to_word (GiveUp BignumHalt ShiftVar)

open wordSem (set_store)

omit [Nonempty α] in
theorem cut0 {ls : spt (word_loc α)} {x : word_loc α} (h : lookup 0 ls = some x) :
    wordSem.cut_env (LS (),LN) ls = some (LS x) := by
  have hs : SUBSET (sptree.domain (LS ())) (sptree.domain ls) := by
    simp [SUBSET,sptree.domain,INSERT,EMPTY]
    exact (Aux.domain_iff _ _).mpr ⟨_,h⟩
  have h0 : SUBSET (sptree.domain (LN : spt Unit)) (sptree.domain ls) := by
    simp [SUBSET,sptree.domain,EMPTY]
  simp only [wordSem.cut_env,wordSem.cut_envs,wordSem.cut_names,hs,h0,if_true,Option.map_some]
  cases ls <;> simp [lookup] at h <;> subst x <;> rfl

def cmd : prog := .Install 3 7 5 1 2 (LS (),LN)
def ret : prog := .Return 0 [3]

structure Job (t : wordSem.state α γ ffi) (bs : List word8) (ws : List word64)
    (cfg : γ) (ps : Output) : Prop where
  emptyC : t.code_buffer.buffer = []
  emptyD : t.data_buffer.buffer = []
  cb : FLOOKUP t.store CodeBuffer = some (Word t.code_buffer.position)
  db : FLOOKUP t.store BitmapBuffer = some (Word t.data_buffer.position)
  spaceC : bs.length ≤ t.code_buffer.space_left
  spaceD : ws.length ≤ t.data_buffer.space_left
  oracle : t.compile_oracle 0 = (cfg,ps)
  compile : t.compile cfg ps = some (bs,ws.map w2w_upper,(shift_seq 1 t.compile_oracle 0).1)

def staged (t : wordSem.state α γ ffi) (b : Nat) (ws : List word64)
    (ls : spt (word_loc α)) (sm sz : Option Nat) :=
  {t with locals := ls, stack_max := sm, locals_size := sz, clock := t.clock - ws.length - 1
          store := updated t b ws.length, data_buffer := advance t ws}

variable {bs : List word8} {ws : List word64} {cfg : γ} {k : Nat}
  {rest : Nat × wordLang.prog × metadata} {ps : Output}
  {pw x raw : word α} {n l : Nat}

omit [Nonempty α] [Nonempty γ] [Nonempty ffi] in
theorem load_code (bi : ByteInfo c t pw x raw bs)
    (h : Job t bs ws cfg ((k,rest)::ps)) :
    wordSem.code_buffer_install (ε := Fin 8) (some (Word (word_add x bytes_in_word)))
      (some (Word (n2w (α := α) bs.length))) (some (Word t.code_buffer.position))
      (wordSem.mem_load_byte_aux t.memory t.mdomain t.be) t.code_buffer =
      some (bs,{position := codeEnd t bs.length,buffer := [],space_left := t.code_buffer.space_left-bs.length}) := by
  have hn : w2n (n2w (α := α) bs.length) = bs.length := Nat.mod_eq_of_lt bi.bound
  rw [wordSem.code_buffer_install,bi.read]
  simp [h.emptyC,h.spaceC,hn,codeEnd,word_add]

omit [Nonempty α] [Nonempty γ] [Nonempty ffi] in
theorem load_data (h : Job t bs ws cfg ((k,rest)::ps)) :
    wordSem.buffer_flush (γ := α) (advance t ws) t.data_buffer.position (dataEnd t ws.length) =
      some (ws.map w2w_upper,{position := dataEnd t ws.length,buffer := [],space_left := t.data_buffer.space_left-ws.length}) := by
  simp [wordSem.buffer_flush,advance,h.emptyD,dataEnd,bytes_in_word,word_mul,word_add]

omit [Nonempty α] [Nonempty γ] [Nonempty ffi] in
theorem install_cmd {ls : spt (word_loc α)} {sm sz : Option Nat}
    (bi : ByteInfo c t pw x raw bs) (h : Job t bs ws cfg ((k,rest)::ps))
    (h0 : lookup 0 ls = some (Loc n l))
    (h1 : lookup 1 ls = some (Word t.data_buffer.position))
    (h2 : lookup 2 ls = some (Word (dataEnd t ws.length)))
    (h3 : lookup 3 ls = some (Word (word_add x bytes_in_word)))
    (h5 : lookup 5 ls = some (Word t.code_buffer.position))
    (h7 : lookup 7 ls = some (Word (n2w bs.length))) :
    evaluate (.Seq cmd ret,staged t bs.length ws ls sm sz) =
      (some (.Result (.Loc n l) [.Loc k 0]),
        {word_new t ((k,rest)::ps) bs.length ws.length with
          locals := LN, locals_size := some 0, clock := t.clock - ws.length - 1}) := by
  let z := {word_new t ((k,rest)::ps) bs.length ws.length with
    locals := insert 3 (Loc k 0) (LS (Loc n l)), locals_size := sz, clock := t.clock - ws.length - 1}
  have he : evaluate (cmd,staged t bs.length ws ls sm sz) = (none,z) := by
    rw [cmd,evaluate]
    simp only [staged,get_var,h1,h2,h3,h5,h7,cut0 h0,load_code bi h,load_data h,h.oracle,h.compile]
    simp only [and_self,if_true]
    rfl
  rw [seq _ he rfl rfl,ret,evaluate]
  simp [wordSem.get_vars,get_var,z,Aux.lookup_insert,Aux.lookup_LS_zero,wordSem.flush_state]

theorem install_run (bi : ByteInfo c t pw x raw bs) (h : Job t bs ws cfg ((k,rest)::ps))
    (ha : arch_width_bits c.arch_width = dimindex α) (hs : shift_length c < dimindex α)
    (hd : good_dimindex α) (n l : Nat) (sm sz : Option Nat) :
    evaluate (Install_code c,ready t ws (Loc n l) (Word pw) sm sz) =
      (some (.Result (.Loc n l) [.Loc k 0]),
        {word_new t ((k,rest)::ps) bs.length ws.length with
          locals := LN, locals_size := some 0, clock := t.clock - ws.length - 1}) := by
  let t0 := ready t ws (Loc n l) (Word pw) sm sz
  let t1 := set_var 1 (Word t.data_buffer.position) t0
  let t2 := set_var 5 (Word t.code_buffer.position) t1
  let t3 := set_var 3 (Word x) t2
  let t4 := set_var 7 (Word raw) t3
  let t5 := set_var 7 (Word (n2w bs.length)) t4
  let t6 := set_var 3 (Word (word_add x bytes_in_word)) t5
  let t7 := set_store BitmapBuffer (Word (dataEnd t ws.length)) t6
  let t8 := set_store CodeBuffer (Word (codeEnd t bs.length)) t7
  have hp : pos {t with data_buffer := advance t ws} = dataEnd t ws.length := by
    simp [pos,advance,dataEnd,h.emptyD]
  have h0 : lookup 0 t0.locals = some (Loc n l) ∧
      lookup 2 t0.locals = some (Word (dataEnd t ws.length)) ∧ lookup 4 t0.locals = some (Word pw) := by
    simp [t0,ready,hp,misc.lookup_fromList2,Aux.lookup_fromList,EVEN]
  have h12 : get_var 4 t2 = some (Word pw) := by
    simp only [get_var,t2,t1,set_var,Aux.lookup_insert,show ¬(4=5) by decide,show ¬(4=1) by decide,if_false,h0.2.2]
  have e1 := asgn 1 (look (t := t0) (k := BitmapBuffer) (a := Word t.data_buffer.position) h.db)
  have e2 := asgn 5 (look (t := t1) (k := CodeBuffer) (a := Word t.code_buffer.position) h.cb)
  have e3 := asgn 3 (get_real_addr_lemma _ _ _ _ x ⟨hs,hd,ha,h12,bi.addr⟩)
  have e4 := asgn 7 (bi.load t3 3 rfl rfl (by simp [get_var,t3,set_var,Aux.lookup_insert]))
  have e5 := asgn 7 (bi.size t4 7 (by simp [get_var,t4,set_var,Aux.lookup_insert]))
  have hv3 : get_var 3 t5 = some (Word x) := by simp [get_var,t5,t4,t3,set_var,Aux.lookup_insert]
  have ep := plus (var_exp hv3) (iconst t5 (arch_bytes c.arch_width))
  rw [show (n2w (arch_bytes c.arch_width) : word α) = bytes_in_word from arch_bytes_word c ha] at ep
  have e6 := asgn 3 ep
  have hv : lookup 0 t6.locals = some (Loc n l) ∧ lookup 1 t6.locals = some (Word t.data_buffer.position) ∧
      lookup 2 t6.locals = some (Word (dataEnd t ws.length)) ∧
      lookup 3 t6.locals = some (Word (word_add x bytes_in_word)) ∧
      lookup 5 t6.locals = some (Word t.code_buffer.position) ∧ lookup 7 t6.locals = some (Word (n2w bs.length)) := by
    simp [t6,t5,t4,t3,t2,t1,set_var,Aux.lookup_insert,h0.1,h0.2.1]
  have e7 := set (k := BitmapBuffer) (var_exp (t := t6) (i := 2) (w := Word (dataEnd t ws.length)) hv.2.2.1) (by simp)
  have e8 := set (k := CodeBuffer) (plus
      (var_exp (t := t7) (i := 5) (w := Word t.code_buffer.position) hv.2.2.2.2.1)
      (var_exp (t := t7) (i := 7) (w := Word (n2w bs.length)) hv.2.2.2.2.2)) (by simp)
  simp only [Install_code,list_Seq]
  rw [seq _ e1 rfl rfl,seq _ e2 rfl rfl,seq _ e3 rfl rfl]
  unfold shiftCount wordLang.ShiftN at e4
  unfold subBytes at e5
  rw [seq _ e4 rfl rfl,seq _ e5 rfl rfl,seq _ e6 rfl rfl,seq _ e7 rfl rfl]
  dsimp only [t7,set_store] at e8
  exact (seq _ e8 rfl rfl).trans (install_cmd (sm := sm) (sz := sz) bi h hv.1 hv.2.1 hv.2.2.1
    hv.2.2.2.1 hv.2.2.2.2.1 hv.2.2.2.2.2)

theorem saved {ns : spt Unit} {a b : spt (word_loc α)}
    (he : wordSem.cut_envs (adjust_sets ns) t.locals = some (a,b))
    (hz : lookup 0 t.locals = some (Loc l1 l2)) :
    sptree.fromAList (sptree.toAList a) = a ∧
    sptree.fromAList (wordSem.env_to_list b t.permute).1 = b := by
  obtain ⟨h1,h2⟩ : wordSem.cut_names (LS ()) t.locals = some a ∧
      wordSem.cut_names (data_to_word.adjust_set ns) t.locals = some b := by
    unfold wordSem.cut_envs adjust_sets at he
    split at he <;> try contradiction
    cases he
    exact ⟨by assumption,by assumption⟩
  constructor
  · have ha : a = LS (Loc l1 l2) := by
      unfold wordSem.cut_names at h1
      split at h1 <;> try contradiction
      cases Option.some.inj h1
      generalize t.locals = ls at hz ⊢
      cases ls <;> simp [lookup] at hz <;> simp [sptree.inter,hz]
    rw [ha]
    simp [sptree.toAList,sptree.foldi,sptree.fromAList,sptree.insert]
  · have hc : wordSem.cut_env (LN,data_to_word.adjust_set ns) t.locals = some b := by
      have h0 : wordSem.cut_names (LN : spt Unit) t.locals = some LN := by
        simp [wordSem.cut_names,SUBSET,sptree.domain,EMPTY]
        cases t.locals <;> rfl
      simp only [wordSem.cut_env,wordSem.cut_envs,h0,h2,Option.map_some]
      cases b <;> rfl
    exact env_to_list_cut_env_IMP _ t _ (wordSem.env_to_list b t.permute).2 _ _ ⟨rfl,hc⟩

theorem union_dom {β : Type} (a b : spt β) :
    sptree.domain (sptree.union b a) = UNION (sptree.domain a) (sptree.domain b) := by
  funext n
  exact propext ((dom_union b a n).trans or_comm)

def entry (t : wordSem.state α γ ffi) (a b : spt (word_loc α)) (rv w u : word_loc α) :=
  wordSem.call_env [rv,Word t.data_buffer.position,w,u] (lookup InstallData_location t.stack_size)
    (wordSem.push_env (a,b) none (wordSem.dec_clock t))

def returned (t : wordSem.state α γ ffi) (bs : List word8) (ws : List word64) (ps : Output) :=
  {word_new t ps bs.length ws.length with
    locals := LN, locals_size := some 0, clock := t.clock - ws.length - 1}

def back (t : wordSem.state α γ ffi) (a b : spt (word_loc α))
    (bs : List word8) (ws : List word64) (ps : Output) (clock : Nat) :=
  {word_new t ps bs.length ws.length with
    locals := sptree.union b a, permute := (wordSem.env_to_list b t.permute).2, clock := clock}

theorem pop_installed {ns : spt Unit} {a b : spt (word_loc α)}
    (he : wordSem.cut_envs (adjust_sets ns) t.locals = some (a,b))
    (hz : lookup 0 t.locals = some (Loc l1 l2)) (rv w u : word_loc α)
    (bs : List word8) (ws : List word64) (ps : Output) (clock : Nat) :
    wordSem.pop_env ({returned (entry t a b rv w u) bs ws ps with clock := clock}) =
      some (back t a b bs ws ps clock) := by
  obtain ⟨h1,h2⟩ := saved he hz
  simp only [wordSem.pop_env,returned,word_new,entry,wordSem.call_env,wordSem.push_env,
    wordSem.dec_clock,Option.map_none,h1,h2]
  rfl

def call (d n l : Nat) (ns : spt Unit) (a b : Nat) : prog :=
  .Call (some ([adjust_var d],adjust_sets ns,.Skip,n,l))
    (some InstallData_location) [1,adjust_var b,adjust_var a] none

theorem call_result {ns : spt Unit} {a b : spt (word_loc α)} {w u : word_loc α}
    {i j d n l : Nat} {md : metadata} {bs : List word8} {ws : List word64} {ps : Output}
    (he : wordSem.cut_envs (adjust_sets ns) t.locals = some (a,b))
    (hz : lookup 0 t.locals = some (Loc l1 l2))
    (hcode : lookup InstallData_location t.code = some (4,InstallData_code c,md))
    (ht : t.clock ≠ 0)
    (h1 : get_var 1 t = some (Word t.data_buffer.position))
    (hi : get_var (adjust_var i) t = some u) (hj : get_var (adjust_var j) t = some w)
    (run : evaluate (InstallData_code c,entry t a b (Loc n l) w u) =
      (some (.Result (.Loc n l) [.Loc k 0]),returned (entry t a b (Loc n l) w u) bs ws ps)) :
    ∃ clock, evaluate (call d n l ns i j,t) =
      (none,set_var (adjust_var d) (Loc k 0) (back t a b bs ws ps clock)) := by
  let r := entry t a b (Loc n l) w u
  let z := returned r bs ws ps
  let ck := min r.clock z.clock
  have hfix : wordSem.fix_clock r (evaluate (InstallData_code c,r)) =
      (some (.Result (.Loc n l) [.Loc k 0]),{z with clock := ck}) := by
    rw [show evaluate (InstallData_code c,r) = _ from run]
    rfl
  have hp := pop_installed he hz (Loc n l) w u bs ws ps ck
  have hdom : sptree.domain (back t a b bs ws ps ck).locals =
      UNION (sptree.domain a) (sptree.domain b) := union_dom a b
  have hargs : wordSem.get_vars [1,adjust_var j,adjust_var i] t =
      some [Word t.data_buffer.position,w,u] := by simp [wordSem.get_vars,h1,hi,hj]
  have hne : sptree.domain (LS ()) ≠ EMPTY := by
    intro eq
    have h : sptree.domain (LS ()) 0 := Or.inl rfl
    rw [eq] at h
    exact h
  have had : ALL_DISTINCT [adjust_var d] := by simp [ALL_DISTINCT]
  refine ⟨ck,?_⟩
  rw [call,evaluate,hargs]
  simp only [wordSem.bad_dest_args,reduceCtorEq,false_and,if_false,wordSem.find_code,
    wordSem.add_ret_loc,hcode,List.length_cons,List.length_nil,if_true,had,not_true_eq_false,
    or_false,he,ht]
  simp only [show (adjust_sets ns).1 = LS () from rfl,hne,if_false]
  unfold r entry at hfix
  split <;> rename_i hb <;> rw [hfix] at hb <;> try contradiction
  · cases hb
    simp only [ne_eq,not_true_eq_false,List.length_cons,List.length_nil,or_false,if_false]
    unfold z r
    split <;> rename_i heq <;> rw [hp] at heq <;> try contradiction
    cases heq
    rw [if_pos hdom,set_vars_sing,evaluate]
  all_goals try cases hb
  rename_i hno _ _ _
  rw [hfix] at hno
  exact (hno _ _ _ rfl).elim

def timed (t : wordSem.state α γ ffi) :=
  {t with clock := wordSem.MustTerminate_limit α, termdep := t.termdep - 1}

theorem run_wrapped {ns : spt Unit} {a b : spt (word_loc α)} {w : word_loc α}
    {i j : Nat} {md md' : metadata} {hv : v} {ts sp : Nat}
    {refs : spt (bvlSem.ref v)} {xs : List (v × word_loc α)}
    (d n l : Nat)
    (he : wordSem.cut_envs (adjust_sets ns) t.locals = some (a,b))
    (hz : lookup 0 t.locals = some (Loc l1 l2))
    (hcode : lookup InstallData_location t.code = some (4,InstallData_code c,md))
    (hc : lookup Install_location t.code = some (3,Install_code c,md'))
    (ht : t.termdep > 1)
    (h1 : get_var 1 t = some (Word t.data_buffer.position))
    (hi : get_var (adjust_var i) t = some (Word pw)) (hj : get_var (adjust_var j) t = some w)
    (bi : ByteInfo c t pw x raw bs) (h : Job t bs ws cfg ((k,rest)::ps))
    (hm : memory_rel c t.be ts refs sp t.store t.memory t.mdomain ((hv,w)::xs))
    (hv' : dataSem.v_to_words hv = some ws) (hd : good_dimindex α)
    (hlt : ws.length < dimword α) :
    evaluate (.MustTerminate (call d n l ns i j),t) =
      (none,set_var (adjust_var d) (Loc k 0) (back t a b bs ws ((k,rest)::ps) t.clock)) := by
  let r := entry (timed t) a b (Loc n l) w (Word pw)
  have hpos : pos r = t.data_buffer.position := by
    simp [pos,r,entry,wordSem.call_env,wordSem.push_env,wordSem.dec_clock,timed,h.emptyD,
      word_add,word_mul,n2w]
  have hr : get_var 0 r = some (Loc n l) ∧ get_var 2 r = some (Word (pos r)) ∧
      get_var 4 r = some w ∧ get_var 6 r = some (Word pw) := by
    rw [hpos]
    change _ ∧ _ ∧ _ ∧ _
    simp [get_var,r,entry,wordSem.call_env,timed,misc.lookup_fromList2,Aux.lookup_fromList,EVEN]
  have hl : dataSem.v_to_list hv = some (ws.map v.Word64) :=
    option_spec (P := fun ys => dataSem.v_to_list hv = some (MAP v.Word64 ys)) hv'
  have hclock : ws.length < r.clock := IMP_LESS_MustTerminate_limit _ hlt
  obtain ⟨sm,sz,eq⟩ := data_loop (t := r) (c := c) (ts := ts) (sp := sp) (refs := refs)
    (xs := xs) (a := w) (md := md) (md' := md') hm hcode hc hl h.spaceD hclock
    hr.1 hr.2.1 hr.2.2.1 hr.2.2.2 hd
  have ha := memory_rel_arch_width _ _ _ _ _ _ _ _ _ hm
  have hs : shift_length c < dimindex α := by
    obtain ⟨_,_,_,_,_,_,hh,_⟩ := hm
    exact hh.2.2.2.2.2.2.1
  have hbi : ByteInfo c r pw x raw bs :=
    ⟨bi.addr,bi.bound,bi.load,bi.size,bi.read⟩
  have hjb : Job r bs ws cfg ((k,rest)::ps) :=
    ⟨h.emptyC,h.emptyD,h.cb,h.db,h.spaceC,h.spaceD,h.oracle,h.compile⟩
  rw [install_run hbi hjb ha hs hd] at eq
  have run : evaluate (InstallData_code c,r) =
      (some (.Result (.Loc n l) [.Loc k 0]),returned r bs ws ((k,rest)::ps)) := by
    simpa only [checked,wordSem.bad_fun_return,if_false,returned] using eq
  obtain ⟨clock,ec⟩ := call_result (t := timed t) (ns := ns) (a := a) (b := b) (d := d)
    (i := i) (j := j) (w := w) (u := Word pw) (n := n) (l := l) (k := k) (md := md) (c := c)
    (bs := bs) (ws := ws) (ps := (k,rest)::ps) he hz hcode
    (Nat.ne_of_gt (Nat.lt_trans (by decide) (TWO_LESS_MustTerminate_limit (α := α)).1)) h1 hi hj run
  rw [evaluate,if_neg (by omega)]
  unfold timed at ec
  rw [ec]
  simp only [reduceCtorEq,if_false]
  rfl

theorem install_eval {ns : spt Unit} {args : List Nat} {hv : v} {p : Nat} {bl : Prop}
    {a b : spt (word_loc α)} (d n l : Nat)
    (hr : state_rel c l1 l2 s t none locs)
    (ht : t.termdep > 1)
    (hv1 : dataSem.get_vars args s.locals =
      some [.RefPtr bl p,hv,.Number (int_of_num (LENGTH ws))])
    (href : lookup p s.refs = some (bvlSem.ByteArray True bs))
    (hwords : dataSem.v_to_words hv = some ws)
    (he : wordSem.cut_envs (adjust_sets ns) t.locals = some (a,b))
    (ho : t.compile_oracle 0 = (cfg,(k,rest)::ps))
    (hcomp : t.compile cfg ((k,rest)::ps) =
      some (bs,ws.map w2w_upper,(shift_seq 1 t.compile_oracle 0).1)) :
    let prog := (data_to_word.assign c n l d closLang.Install args (some ns)).1
    short t prog ∨
      bs.length ≤ t.code_buffer.space_left ∧ ws.length ≤ t.data_buffer.space_left ∧
      evaluate (prog,t) =
        (none,set_var (adjust_var d) (Loc k 0) (back t a b bs ws ((k,rest)::ps) t.clock)) := by
  obtain ⟨i,j,z,u,w,num,rfl,hi,hj,hz,hm⟩ := three hr hv1
  obtain ⟨pw,x,rfl,_,haddr,hbound,⟨raw,hload,hsize⟩,_,hread⟩ := byte_view hr hi href hm
  have hm' := memory_rel_tl _ _ _ _ _ _ _ _ _ _ hm
  have hm'' := memory_rel_tl _ _ _ _ _ _ _ _ _ _ hm'
  let tail := prog.MustTerminate (call d n l ns i j)
  let q := checkCode c i tail
  change short t (checkData c z q) ∨ _ ∧ _ ∧ evaluate (checkData c z q,t) = _
  rcases data_check hr hz hm'' q with h|⟨hd,hlt,ls,hl,eq⟩
  · exact .inl h
  have bi : ByteInfo c t pw x raw bs := ⟨haddr,hbound,hload,hsize,hread⟩
  rcases code_check hr hl hi bi tail with h|⟨hb,ls',hl',h1,eq'⟩
  · obtain ⟨r,er,hf⟩ := h
    exact .inl ⟨_,eq.trans er,hf⟩
  refine .inr ⟨hb,hd,eq.trans (eq'.trans ?_)⟩
  let r := {t with locals := ls'}
  obtain ⟨ec,ed,hcb,_,hdb,_⟩ := hr.2.2.2.2.2.2.1
  have job : Job r bs ws cfg ((k,rest)::ps) := ⟨ec,ed,hcb,hdb,hb,hd,ho,hcomp⟩
  have br : ByteInfo c r pw x raw bs := ⟨haddr,hbound,hload,hsize,hread⟩
  obtain ⟨⟨md,hcode⟩,⟨md',hc⟩⟩ := stub_lookups hr.2.2.2.2.2.1
  have he' : wordSem.cut_envs (adjust_sets ns) r.locals = some (a,b) := (hl'.2.2.2 ns).trans he
  have h0 : lookup 0 r.locals = some (Loc l1 l2) := hl'.1.trans (hr.2.2.2.2.2.2.2.2.2.2.2.1 rfl)
  have hi' : get_var (adjust_var i) r = some (Word pw) := (hl'.2.1 i).trans hi
  have hj' : get_var (adjust_var j) r = some w := (hl'.2.1 j).trans hj
  exact run_wrapped (md := md) (md' := md') (ts := THE s.tstamps) (refs := s.refs) (sp := s.space)
    (xs := (.Number (int_of_num (LENGTH ws)),num)::roots s t)
    d n l he' h0 hcode hc ht h1 hi' hj' br job hm' hwords hr.2.2.2.2.2.2.2.1 hlt

omit [Nonempty γ] [Nonempty ffi] in
theorem install_post {a b : spt (word_loc α)} {bsize dsize : Nat}
    (hr : state_rel c l1 l2 s {t with locals := sptree.union b a} none locs)
    (hp : ptr_eq_link c s t)
    (hb : bsize ≤ t.code_buffer.space_left) (hd : dsize ≤ t.data_buffer.space_left)
    (parts : Parts) (ho : (s.compile_oracle 0).2 = parts) (d k : Nat)
    (bs : List word8) (ws : List word64) (eb : bsize = bs.length) (ed : dsize = ws.length) :
    let r := set_var (adjust_var d) (Loc k 0)
      (back t a b bs ws (parts.map (compile_part c)) t.clock)
    state_rel c l1 l2 (dataSem.set_var d (.CodePtr k) (data_new s parts)) r none locs ∧
      ptr_eq_link c (data_new s parts) r := by
  subst bsize dsize
  let z := back t a b bs ws (parts.map (compile_part c)) t.clock
  have hr' : state_rel c l1 l2 (data_new s parts) z none locs :=
    installed hr hb hd parts ho (wordSem.env_to_list b t.permute).2
  have hmem := memory_rel_CodePtr _ _ _ _ _ _ _ _ _ k (mem hr')
  constructor
  · exact result_rel hr' d _ _ _ _ _ _ _ _ _ (temps_refl _) (fun _ _ _ => rfl)
      (backendProps.option_le_refl _) hmem
  · exact ⟨hp.1,show t.ptr_eq_oracle.map (shift_seq 1) = some (shift_seq 1 s.ptr_eq_oracle)
      by rw [hp.2]; rfl⟩

end Aux.M19PartD
