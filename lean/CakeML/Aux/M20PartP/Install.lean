import CakeML.Aux.M20PartP.Leaf

noncomputable section
namespace Aux.M20PartP
open Classical HOL stackLang stackSem stack_names misc
open backend_common (metadata)
open wordSem (word_loc)
variable {α C F : Type} {f : spt Nat}
variable {c : Compiler C} {s : state α C F}

theorem keyUpdate (L : Laws α F c f) (s : state α C F) (m : fmap Nat (word_loc α)) (k : Nat) (v : word_loc α) :
    MAP_KEYS (tlookup f) (FUPDATE m (k,v)) =
      FUPDATE (MAP_KEYS (tlookup f) m) (tlookup f k,v) :=
  congrArg state.regs (L.put k v {s with regs := m})

theorem renOracle (c : Compiler C) (f : spt Nat) (s : state α C F) (n : Nat) :
    (ren c f s).compile_oracle n =
    ((s.compile_oracle n).1,compile f (s.compile_oracle n).2.1,(s.compile_oracle n).2.2) := rfl

theorem entriesId (l : List Entry) : l.map (fun (k,p,md) => (k,(p,md))) = l := by
  exact List.map_id l

set_option maxHeartbeats 2000000 in
theorem simInstall (L : Laws α F c f) (h : Good c f s) (ptr len cp dp de r : Nat) :
    Sim c f (.Install ptr len cp dp de r) s := by
  unfold Sim
  rw [comp,evaluate,evaluate]
  have cb : (ren c f s).code_buffer = s.code_buffer := rfl
  have db : (ren c f s).data_buffer = s.data_buffer := rfl
  have st : ¬(ren c f s).use_stack = true := h.stack
  have cc : (ren c f s).compile = c := rfl
  simp only [find_name, L.get,renMem,renDom,renBe,cb,db,st,h.stack,Bool.false_eq_true,if_false,cc,h.compiler,
    shift_seq,renOracle,Function.comp_apply]
  split
  · rfl
  split
  · obtain ⟨cfg,l,bm,eq⟩ : ∃ cfg l bm, s.compile_oracle 0 = (cfg,l,bm) :=
      ⟨_,_,_,rfl⟩
    have hr := renRestrict L s s.ffi_save_regs
    simp only [ren] at hr
    have upd := keyUpdate L s
    cases s
    dsimp only at eq hr ⊢
    rw [eq]
    cases l with
    | nil => cases c cfg (compile f ([] : List Entry)) <;> rfl
    | cons a l =>
      obtain ⟨k,p,md⟩ := a
      cases e : c cfg (compile f ((k,p,md)::l)) with
      | none => rfl
      | some y =>
        obtain ⟨bs,cfg'⟩ := y
        simp only [compile, List.map_cons, prog_comp, true_and]
        split
        · simp only [post,ren,entriesId,upd,hr]
          rw [← renUnion]
          rfl
        · rfl
  · rfl

end Aux.M20PartP
