import CakeML.Aux.M20PartP.Inst
import CakeML.Aux.M20PartP.Code
import CakeML.Aux.M12PartA.Trees

noncomputable section
namespace Aux.M20PartP
open Classical HOL stackLang stackSem stack_names misc
open backend_common (metadata)
open wordSem (word_loc)
variable {α C F : Type} {f : spt Nat}

abbrev Entry := Nat × prog × metadata
abbrev Compiler (C : Type) := C → List Entry → Option (List (word (Fin 8)) × C)
variable {c : Compiler C} {s : state α C F}

def renCode (f : spt Nat) (t : spt (prog × metadata)) :=
  sptree.fromAList (compile f (sptree.toAList t))

def ren (c : Compiler C) (f : spt Nat) (s : state α C F) : state α C F :=
  {s with
    regs := MAP_KEYS (tlookup f) s.regs, compile := c,
    compile_oracle := PAIR_MAP I (PAIR_MAP (compile f) I) ∘ s.compile_oracle,
    code := renCode f s.code, ffi_save_regs := IMAGE (tlookup f) s.ffi_save_regs}

structure Good (c : Compiler C) (f : spt Nat) (s : state α C F) : Prop where
  alloc : ¬s.use_alloc = true
  store : ¬s.use_store = true
  stack : ¬s.use_stack = true
  compiler : s.compile = fun cfg => c cfg ∘ compile f

structure Laws (α F : Type) (c : Compiler C) (f : spt Nat) : Prop where
  bij : BIJ (tlookup f) UNIV UNIV
  get : ∀ i (s : state α C F), get_var (tlookup f i) (ren c f s) = get_var i s
  put : ∀ i w (s : state α C F), ren c f (set_var i w s) = set_var (tlookup f i) w (ren c f s)
  ins : ∀ i (s : state α C F), inst (inst_find_name f i) (ren c f s) = (inst i s).map (ren c f)
  shm : ∀ op r a (s : state α C F), sh_mem_op op (tlookup f r) a (ren c f s) =
    ((sh_mem_op op r a s).1,ren c f (sh_mem_op op r a s).2)
  loc : ∀ (s : state α C F) a b, loc_check (ren c f s).code (a,b) = loc_check s.code (a,b)
  find : ∀ d (s : state α C F), find_code (dest_find_name f d) (ren c f s).regs (ren c f s).code =
    (find_code d s.regs s.code).map (comp f)

def post (c : Compiler C) (f : spt Nat) (z : Option (result α) × state α C F) :=
  (z.1, ren c f z.2)

def Sim (c : Compiler C) (f : spt Nat) (p : prog) (s : state α C F) :=
  evaluate (comp f p,ren c f s) = post c f (evaluate (p,s))

theorem goodEval (h : Good c f s) (p : prog) : Good c f (evaluate (p,s)).2 := by
  obtain ⟨a,b,d,_,_,_,_,e⟩ := stackProps.evaluate_consts p s _ _ (Prod.eta _).symm
  exact ⟨a ▸ h.alloc,b ▸ h.store,d ▸ h.stack,e.trans h.compiler⟩

theorem goodFix (h : Good c f s) (p : prog) : Good c f (fix_clock s (evaluate (p,s))).2 := by
  have g := goodEval h p
  exact ⟨g.alloc,g.store,g.stack,g.compiler⟩

theorem goodDec (h : Good c f s) : Good c f (dec_clock s) :=
  ⟨h.alloc,h.store,h.stack,h.compiler⟩

theorem renEmpty (L : Laws α F c f) (s : state α C F) :
    empty_env (ren c f s) = ren c f (empty_env s) := by
  have e : MAP_KEYS (tlookup f) (FEMPTY : fmap Nat (word_loc α)) = FEMPTY := by
    apply Aux.fmap_ext
    intro n
    obtain ⟨k,_,rfl⟩ := L.bij.2.2 n trivial
    exact L.get k {s with regs := FEMPTY}
  simp [ren,empty_env,e]

theorem renRestrict (L : Laws α F c f) (s : state α C F) (keep : HOL.set Nat) :
    MAP_KEYS (tlookup f) (restrict_regs s.regs keep) =
      restrict_regs (ren c f s).regs (IMAGE (tlookup f) keep) := by
  apply Aux.fmap_ext
  intro n
  obtain ⟨k,_,rfl⟩ := L.bij.2.2 n trivial
  have h : IMAGE (tlookup f) keep (tlookup f k) ↔ keep k := by
    simp [IMAGE, imageEq L.bij]
  refine (L.get k {s with regs := restrict_regs s.regs keep}).trans ?_
  change (if keep k then s.regs.look k else none) =
    (if IMAGE (tlookup f) keep (tlookup f k) then (ren c f s).regs.look (tlookup f k) else none)
  rw [show (ren c f s).regs.look (tlookup f k) = s.regs.look k from L.get k s]
  simp only [h]

theorem renFindSub (L : Laws α F c f) (s : state α C F) (d : Nat ⊕ Nat) (i : Nat) :
    find_code (dest_find_name f d) (fdomsub (ren c f s).regs (tlookup f i)) (ren c f s).code =
    (find_code d (fdomsub s.regs i) s.code).map (comp f) := by
  have e : IMAGE (tlookup f) (COMPL (INSERT i EMPTY)) = COMPL (INSERT (tlookup f i) EMPTY) := by
    funext n
    obtain ⟨k,_,rfl⟩ := L.bij.2.2 n trivial
    simp [IMAGE, imageEq L.bij,COMPL,INSERT,EMPTY]
  have eq := renRestrict L s (COMPL (INSERT i EMPTY))
  rw [e] at eq
  change MAP_KEYS (tlookup f) (fdomsub s.regs i) = fdomsub (ren c f s).regs (tlookup f i) at eq
  rw [← eq]
  exact L.find d {s with regs := fdomsub s.regs i}

theorem renUnion (f : spt Nat) (t : spt (prog × metadata)) (l : List Entry) :
    sptree.union (renCode f t) (sptree.fromAList (compile f l)) =
    renCode f (sptree.union t (sptree.fromAList l)) := by
  apply Aux.M12PartA.tree_ext
    (Aux.M12PartA.wf_union _ _ (Aux.M12PartC.wf_fromAList _) (Aux.M12PartC.wf_fromAList _))
    (Aux.M12PartC.wf_fromAList _)
  intro n
  simp only [renCode, Aux.lookup_union, codeLookup]
  simp only [Aux.lookup_fromAList, compile, lookupProgMap]
  cases sptree.lookup n t <;> rfl

end Aux.M20PartP
