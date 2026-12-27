import CakeML.Aux.M20PartL.Io

open Classical HOL
open backend_common (metadata)
open ffi (ffiname)
open labLang (Section_num line sec Label LabAsm Lab Jump)
open labProps (sec_labels_ok)
open labSem (loc_to_pc asm_fetch_aux is_Label upd_pc upd_reg inc_pc)
open misc (good_dimindex app_list append)
open sptree (domain lookup)
open stackLang (prog)
open stackProps (call_args)
open stackSem (result evaluate)
open stack_alloc (next_lab)
open stack_to_lab (flatten find_lab compile_jump prog_to_section)
open targetSem (machine_result)
open wordSem (word_loc Word Loc)
namespace Aux.M20PartL
variable {α β γ : Type} {I : Layout} {s u : stackSem.state α β γ}
    {t v w : labSem.state α β γ} {p q : prog} {n l pc : Nat} {cs bs : List Nat}
    {r : Option (result α)} {top : Prop} {ls : List line} {code : List sec}

abbrev Blocks := List (Nat × prog × metadata)

def Good (ps : Blocks) :=
  EVERY (fun (n,p,_) => Valid n (stackProps.extract_labels p)) ps ∧ ALL_DISTINCT (MAP Prod.fst ps)

structure Extend (I : Layout) : Prop where
  ok : ∀ (ps : Blocks), Good ps → EVERY sec_labels_ok (MAP prog_to_section ps)
  add : ∀ {ps : Blocks} {c n p md}, Good ps → EVERY sec_labels_ok c →
    ¬MEM n (MAP Section_num c) → ALOOKUP ps n = some (p,md) →
    EVERY (labProps.sec_label_ok n) (lines True p n (next_lab p 2) [] []) →
    ∃ pc, I pc (lines True p n (next_lab p 2) [] []) (c ++ MAP prog_to_section ps) ∧
      loc_to_pc n 0 (c ++ MAP prog_to_section ps) = some pc

theorem grow (c d : List sec) : isPREFIX c (c ++ d) :=
  (Aux.isPREFIX_iff _ _).mpr (List.prefix_append _ _)

theorem blockLabels (E : Extend I) {ps : Blocks} {md} (h : Good ps)
    (hx : ALOOKUP ps n = some (p,md)) :
    EVERY (labProps.sec_label_ok n) (lines True p n (next_lab p 2) [] []) := by
  have hv := every.mp (E.ok ps h) (prog_to_section (n,p,md))
    (List.mem_map_of_mem (Aux.ALOOKUP_some_mem ps n (p,md) hx))
  simp only [prog_to_section,sec_labels_ok,appJoin] at hv
  exact every.mpr fun x hx => every.mp hv x (List.mem_append_left _ hx)

theorem sectionNums (ps : Blocks) :
    MAP Section_num (MAP prog_to_section ps) = MAP Prod.fst ps := by
  unfold MAP
  rw [List.map_map]
  apply List.map_congr_left
  rintro ⟨n,p,md⟩ _
  simp [prog_to_section,Section_num]

theorem growDomain (ps : Blocks) (h : Rel I s t) :
    domain (sptree.union s.code (sptree.fromAList ps)) =
    LIST_TO_SET (MAP Section_num (t.code ++ MAP prog_to_section ps)) := by
  have hd := h.2.2.2.2.2.2.2.2.2.1
  funext k
  apply propext
  rw [Aux.domain_iff]
  change (∃ _, _) ↔ k ∈ (t.code ++ MAP prog_to_section ps).map Section_num
  have nums := sectionNums ps
  unfold MAP at nums ⊢
  rw [List.map_append,nums,List.mem_append,Aux.lookup_union,Aux.lookup_fromAList]
  have hk : k ∈ MAP Section_num t.code ↔ ∃ v, lookup k s.code = some v := by
    rw [←Aux.domain_iff,hd]
    rfl
  unfold MAP at hk
  rw [hk,←not_not (a := k ∈ ps.map Prod.fst),←Aux.ALOOKUP_none_iff]
  cases lookup k s.code <;> cases ALOOKUP ps k <;> simp

theorem growCode (L : Rules I) (E : Extend I) (h : Rel I s t) {ps : Blocks}
    (hg : Good ps) (ha : ∀ n p md, (n,p,md) ∈ ps → Args p t)
    (i : Nat) (p : prog) (md : metadata)
    (hi : lookup i (sptree.union s.code (sptree.fromAList ps)) = some (p,md)) :
    Args p t ∧ ∃ pc, I pc (lines True p i (next_lab p 2) [] []) (t.code ++ MAP prog_to_section ps) ∧
      loc_to_pc i 0 (t.code ++ MAP prog_to_section ps) = some pc := by
  rw [Aux.lookup_union,Aux.lookup_fromAList] at hi
  cases he : lookup i s.code with
  | some v =>
    rw [he] at hi
    cases hi
    obtain ⟨ha,pc,hc,hl⟩ := codeAt h he
    exact ⟨ha,pc,L.keep hc (grow _ _),L.loc hl (grow _ _)⟩
  | none =>
    rw [he] at hi
    change ALOOKUP ps i = some (p,md) at hi
    have hn : ¬ MEM i (MAP Section_num t.code) := by
      change ¬LIST_TO_SET _ i
      rw [←h.2.2.2.2.2.2.2.2.2.1,Aux.domain_iff,he]
      simp
    exact ⟨ha _ _ _ (Aux.ALOOKUP_some_mem _ _ _ hi),
      E.add hg h.2.2.2.2.2.2.2.2.2.2.1 hn hi (blockLabels E hg hi)⟩

open misc (shift_seq)
open targetSem (get_reg_value)
open wordSem (buffer)

noncomputable def installed (t : labSem.state α β γ) (ps : Blocks) (cb : buffer α (Fin 8))
    (key pc : Nat) :=
  {t with
    regs := UPDATE t.ptr_reg (Loc key 0) (fun i => get_reg_value (t.cc_regs 0 i) (t.regs i) Word),
    fp_regs := t.cc_fp_regs 0, pc := pc, code := t.code ++ MAP prog_to_section ps,
    cc_regs := shift_seq 1 t.cc_regs, cc_fp_regs := shift_seq 1 t.cc_fp_regs,
    compile_oracle := shift_seq 1 t.compile_oracle, code_buffer := cb}

noncomputable def added (s : stackSem.state α β γ) (ps : Blocks) (cb : buffer α (Fin 8))
    (key : Nat) (bm : List (word α)) (r : Nat) :=
  {s with
    regs := FUPDATE (stackSem.restrict_regs s.regs s.ffi_save_regs) (r,Loc key 0),
    fp_regs := FEMPTY, bitmaps := s.bitmaps ++ bm, code_buffer := cb,
    code := sptree.union s.code (sptree.fromAList ps), compile_oracle := shift_seq 1 s.compile_oracle}

theorem installRel (L : Rules I) (E : Extend I) (h : Rel I s t)
    {cfg : β} {ps : Blocks} {bm : List (word α)} (ho : s.compile_oracle 0 = (cfg,ps,bm))
    (cb : buffer α (Fin 8)) (key pc a b : Nat) :
    Rel I (added s ps cb key bm t.ptr_reg)
      (installed (inc_pc (upd_reg t.link_reg (Loc a b) t)) ps cb key pc) := by
  have hg := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0
  rw [ho] at hg
  simp only at hg
  have good : Good ps := ⟨every.mpr (fun x hx => (every.mp hg.1 x hx).2),hg.2⟩
  have args (n p md) (hx : (n,p,md) ∈ ps) : Args p t := (every.mp hg.1 _ hx).1
  refine ⟨?_,fun _ _ he => (by cases he),h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1,
    growCode L E h good args,growDomain (t := t) ps h,?_,h.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,fun i n => h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i (n+1),h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,rfl,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,?_,
    fun i => h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (i+1),h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  · intro i x hx
    change UPDATE t.ptr_reg (Loc key 0)
      (fun j => get_reg_value (t.cc_regs 0 j) ((inc_pc (upd_reg t.link_reg (Loc a b) t)).regs j) Word) i = x
    by_cases hi : i = t.ptr_reg
    · subst i
      simpa [added,FLOOKUP,FUPDATE,UPDATE] using hx
    · simp only [added,FLOOKUP,FUPDATE,if_neg hi] at hx
      rw [UPDATE,if_neg (Ne.symm hi)]
      exact saved h (fun j hj => h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j 0 hj) a b hx
  · apply every.mpr
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact every.mp h.2.2.2.2.2.2.2.2.2.2.1 x hx
    · exact every.mp (E.ok ps good) x hx
  · funext i
    exact congrFun h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (i+1)

end Aux.M20PartL
