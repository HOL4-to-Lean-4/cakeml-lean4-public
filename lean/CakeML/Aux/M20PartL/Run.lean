import CakeML.Aux.M20PartL.Mem
import CakeML.Aux.M20PartL.Entry
import CakeML.Aux.M20PartL.Props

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

abbrev Layout := Nat → List line → List sec → Prop

/- Keep the layout predicate as a parameter so that this development can be
imported by the module defining code_installed. Rel is definitionally equal
to state_rel at that instantiation. -/
def Rel (I : Layout) {α γ ffi : Type} (s : stackSem.state α γ ffi) (t : labSem.state α γ ffi) : Prop :=
  (∀ (n : Nat) (v : word_loc α), FLOOKUP (stackSem.state.regs s) n = some v → labSem.state.regs t n = v) ∧
    (∀ (n : Nat) (v : word (Fin 64)), FLOOKUP (stackSem.state.fp_regs s) n = some v → labSem.state.fp_regs t n = v) ∧
      labSem.state.mem t = stackSem.state.memory s ∧
        labSem.state.mem_domain t = stackSem.state.mdomain s ∧
          labSem.state.shared_mem_domain t = stackSem.state.sh_mdomain s ∧
            labSem.state.be t = (stackSem.state.be s = true) ∧
              labSem.state.ffi t = stackSem.state.ffi s ∧
                labSem.state.clock t = stackSem.state.clock s ∧
                  (∀ (n : Nat) (prog : prog) (md : metadata),
                      lookup n (stackSem.state.code s) = some (prog, md) →
                        call_args prog (labSem.state.ptr_reg t) (labSem.state.len_reg t) (labSem.state.ptr2_reg t)
                            (labSem.state.len2_reg t) (labSem.state.link_reg t) ∧
                          ∃ pc,
                            I pc (append (Prod.fst (flatten True prog n (next_lab prog 2) [] [])))
                                (labSem.state.code t) ∧
                              loc_to_pc n 0 (labSem.state.code t) = some pc) ∧
                    domain (stackSem.state.code s) = LIST_TO_SET (MAP Section_num (labSem.state.code t)) ∧
                      EVERY sec_labels_ok (labSem.state.code t) ∧
                        ¬labSem.state.failed t ∧
                          ¬labSem.state.link_reg t = labSem.state.len_reg t ∧
                            ¬labSem.state.link_reg t = labSem.state.ptr_reg t ∧
                              ¬labSem.state.link_reg t = labSem.state.len2_reg t ∧
                                ¬labSem.state.link_reg t = labSem.state.ptr2_reg t ∧
                                  ¬IN (labSem.state.link_reg t) (stackSem.state.ffi_save_regs s) ∧
                                    (∀ (k : Nat) (i : ffiname) (n : Nat),
                                        IN k (stackSem.state.ffi_save_regs s) → labSem.state.io_regs t n i k = none) ∧
                                      (∀ (k n : Nat),
                                          IN k (stackSem.state.ffi_save_regs s) → labSem.state.cc_regs t n k = none) ∧
                                        (∀ (x : word α),
                                            IN x (stackSem.state.mdomain s) → w2n x % (dimindex α / 8) = 0) ∧
                                          (∀ (x : word α),
                                              IN x (stackSem.state.sh_mdomain s) → w2n x % (dimindex α / 8) = 0) ∧
                                            stackSem.state.code_buffer s = labSem.state.code_buffer t ∧
                                              (stackSem.state.compile s = fun c p =>
                                                  labSem.state.compile t c (MAP prog_to_section p)) ∧
                                                (labSem.state.compile_oracle t = fun n =>
                                                    let (c, (p, _)) := stackSem.state.compile_oracle s n;
                                                    (c, MAP prog_to_section p)) ∧
                                                  (∀ (k : Nat),
                                                      let (_, (ps, _)) := stackSem.state.compile_oracle s k;
                                                      EVERY
                                                          (fun (n, (p, _)) =>
                                                            call_args p (labSem.state.ptr_reg t)
                                                                (labSem.state.len_reg t) (labSem.state.ptr2_reg t)
                                                                (labSem.state.len2_reg t) (labSem.state.link_reg t) ∧
                                                              EVERY (fun (l1, l2) => l1 = n ∧ ¬l2 = 0 ∧ ¬l2 = 1)
                                                                  (stackProps.extract_labels p) ∧
                                                                ALL_DISTINCT (stackProps.extract_labels p))
                                                          ps ∧
                                                        ALL_DISTINCT (MAP Prod.fst ps)) ∧
                                                    ¬stackSem.state.use_stack s = true ∧
                                                      ¬stackSem.state.use_store s = true ∧
                                                        ¬stackSem.state.use_alloc s = true ∧ good_dimindex α

noncomputable def width (ls : List line) := LENGTH (FILTER ((fun x => ¬x) ∘ is_Label) ls)
noncomputable def lines (top : Prop) (p : prog) (n l : Nat) (cs bs : List Nat) :=
  append (flatten top p n l cs bs).1

def Args (p : prog) (t : labSem.state α β γ) :=
  call_args p t.ptr_reg t.len_reg t.ptr2_reg t.len2_reg t.link_reg

def Has (code : List sec) (n m : Nat) := ∃ pc, loc_to_pc n m code = some pc
def Tags (code : List sec) (n : Nat) (cs bs : List Nat) :=
  ∀ k ∈ cs ++ bs ++ [0], Has code n k

def Frame (t v : labSem.state α β γ) :=
  v.len_reg = t.len_reg ∧ v.ptr_reg = t.ptr_reg ∧ v.len2_reg = t.len2_reg ∧
    v.ptr2_reg = t.ptr2_reg ∧ v.link_reg = t.link_reg ∧ isPREFIX t.code v.code

def more (t : labSem.state α β γ) (k : Nat) := {t with clock := t.clock+k}
/-- A fixed clock allowance suffices for every further clock extension. -/
def Path (t v : labSem.state α β γ) :=
  Frame t v ∧ ∃ k, ∀ j, labSem.evaluate (more t (k+j)) = labSem.evaluate (more v j)

def ToLoc (I : Layout) (s : stackSem.state α β γ) (t : labSem.state α β γ) (a b : Nat) :=
  (∀ i, IS_SOME (lookup i s.code) → IS_SOME (loc_to_pc i 0 t.code)) ∧
  ∀ k, loc_to_pc a b t.code = some k → k = t.pc ∧ Rel I s t

def Finish (s : stackSem.state α β γ) (t : labSem.state α β γ) (z : machine_result) :=
  ∃ k v, labSem.evaluate (more t k) = (z,v) ∧ v.ffi = s.ffi

/-- Observable exit conditions after executing a flattened block. The PC argument
is used only when control falls through the block. -/
def Post (I : Layout) (s : stackSem.state α β γ) (t : labSem.state α β γ)
    (n : Nat) (cs bs : List Nat) (pc : Nat) : Option (result α) → Prop
  | none => t.pc = pc ∧ Rel I s t
  | some (.Result (.Loc a b)) | some (.Exception (.Loc a b)) => ToLoc I s t a b
  | some (.Break i) => ToLoc I s t n (find_lab i bs)
  | some (.Continue i) => Rel I s t ∧ I t.pc [LabAsm (Jump (Lab n (find_lab i cs))) 0 [] 0] t.code
  | some .TimeOut => t.ffi = s.ffi ∧ t.clock = 0
  | some (.Halt (.Word a)) =>
    Finish s t (if a = n2w 0 then .Halt .Success else .Halt .Resource_limit_hit)
  | some (.Halt (.Loc _ _)) => Finish s t .Error
  | some (.FinalFFI e) => Finish s t (.Halt (.FFI_outcome e))
  | _ => False

def Run (I : Layout) (t : labSem.state α β γ) (n : Nat) (cs bs : List Nat) (pc : Nat)
    (r : Option (result α)) (u : stackSem.state α β γ) :=
  ∃ v, Path t v ∧ Post I u v n cs bs pc r

def Correct (I : Layout) (p : prog) (s : stackSem.state α β γ) :=
  ∀ ⦃r u top n l cs bs⦄ ⦃t : labSem.state α β γ⦄, evaluate (p,s) = (r,u) → r ≠ some .Error →
    Rel I s t → Args p t → I t.pc (lines top p n l cs bs) t.code → Tags t.code n cs bs →
    Run I t n cs bs (t.pc + width (lines top p n l cs bs)) r u

def Earlier (I : Layout) (p : prog) (s : stackSem.state α β γ) :=
  ∀ q (u : stackSem.state α β γ), (u.clock < s.clock ∨
    u.clock ≤ s.clock ∧ stackLang.prog_size q < stackLang.prog_size p) → Correct I q u

structure Rules (I : Layout) : Prop where
  cons : ∀ pc x xs c, I pc (x::xs) c ↔
    (if is_Label x then
      (match x with
      | .Label a b _ => loc_to_pc a b c = some pc
      | _ => ARB) ∧ I pc xs c
    else asm_fetch_aux pc c = some x ∧ I (pc + 1) xs c)
  nil : ∀ pc c, I pc [] c
  split : ∀ {pc xs ys c}, I pc (xs ++ ys) c → I pc xs c ∧ I (pc+width xs) ys c
  keep : ∀ {pc xs c d}, I pc xs c → isPREFIX c d → I pc xs d
  loc : ∀ {n m c pc d}, loc_to_pc n m c = some pc → isPREFIX c d → loc_to_pc n m d = some pc

variable {α β γ : Type} {I : Layout} {s u : stackSem.state α β γ}
    {t v w : labSem.state α β γ} {p q : prog} {n l pc : Nat} {cs bs : List Nat}
    {r : Option (result α)} {top : Prop} {ls : List line} {code : List sec}

theorem reflPrefix {A : Type} (xs : List A) : isPREFIX xs xs :=
  (Aux.isPREFIX_iff _ _).mpr (List.prefix_refl _)

theorem frameRefl (t : labSem.state α β γ) : Frame t t :=
  ⟨rfl,rfl,rfl,rfl,rfl,reflPrefix _⟩

theorem pathRefl (t : labSem.state α β γ) : Path t t :=
  ⟨frameRefl _,0,fun j => by rw [Nat.zero_add]⟩

theorem frameTrans (h : Frame t v) (g : Frame v w) : Frame t w :=
  ⟨g.1.trans h.1,g.2.1.trans h.2.1,g.2.2.1.trans h.2.2.1,
    g.2.2.2.1.trans h.2.2.2.1,g.2.2.2.2.1.trans h.2.2.2.2.1,
    (Aux.isPREFIX_iff _ _).mpr (((Aux.isPREFIX_iff _ _).mp h.2.2.2.2.2).trans
      ((Aux.isPREFIX_iff _ _).mp g.2.2.2.2.2))⟩

theorem pathTrans (h : Path t v) (g : Path v w) : Path t w := by
  obtain ⟨f,k,hk⟩ := h
  obtain ⟨d,l,hl⟩ := g
  exact ⟨frameTrans f d,k+l,fun j => by rw [Nat.add_assoc,hk,hl]⟩

theorem pre (h : Path t v) (g : Run I v n cs bs pc r u) : Run I t n cs bs pc r u := by
  obtain ⟨w,hw,he⟩ := g
  exact ⟨w,pathTrans h hw,he⟩

theorem now (h : Post I u t n cs bs pc r) : Run I t n cs bs pc r u :=
  ⟨_,pathRefl _,h⟩

theorem finishPre {z} (h : Path t v) (g : Finish s v z) : Finish s t z := by
  obtain ⟨k,hk⟩ := h.2
  obtain ⟨l,u,hu,hf⟩ := g
  exact ⟨k+l,u,(hk l).trans hu,hf⟩

theorem frameArgs (h : Frame t v) (a : Args p t) : Args p v := by
  unfold Args at *
  rw [h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1]
  exact a

theorem tagsKeep (L : Rules I) {d} (a : Tags code n cs bs) (h : isPREFIX code d) : Tags d n cs bs := by
  intro k hk
  obtain ⟨pc,hp⟩ := a k hk
  exact ⟨pc,L.loc hp h⟩

theorem widthApp (xs ys : List line) : width (xs ++ ys) = width xs + width ys := by
  induction xs with
  | nil => simp [width,LENGTH,FILTER]
  | cons x xs ih =>
    unfold width LENGTH at *
    simp only [List.cons_append,FILTER]
    split <;> simp [ih,Nat.add_right_comm]

theorem appJoin (xs ys : app_list line) : append (.Append xs ys) = append xs ++ append ys :=
  (misc.append_thm (γ := Nat) xs ys ([] : List Nat)).1
theorem appSingle (xs : List line) : append (.List xs) = xs := by
  simp [append,misc.append_aux]

theorem relLook (h : Rel I s t) (n : Nat) (hn : IS_SOME (lookup n s.code)) :
    IS_SOME (loc_to_pc n 0 t.code) := by
  cases he : lookup n s.code with
  | none => rw [he] at hn; exact False.elim hn
  | some pm =>
    rcases pm with ⟨p,m⟩
    obtain ⟨k,_,hk⟩ := (h.2.2.2.2.2.2.2.2.1 _ _ _ he).2
    rw [hk]
    exact True.intro

theorem relPc (h : Rel I s t) (pc : Nat) : Rel I s (upd_pc pc t) := h
theorem relDec (h : Rel I s t) : Rel I (stackSem.dec_clock s) (labSem.dec_clock t) := by
  obtain ⟨a,b,c,d,e,f,g,h,i⟩ := h
  exact ⟨a,b,c,d,e,f,g,congrArg (· - 1) h,i⟩

theorem zeroRun (h : Rel I s t) (hz : s.clock = 0) (hf : u.ffi = s.ffi) :
    Run I t n cs bs pc (some .TimeOut) u :=
  now ⟨h.2.2.2.2.2.2.1.trans hf.symm,h.2.2.2.2.2.2.2.1.trans hz⟩

theorem changePc {pc'} (hn : r ≠ none) (h : Run I t n cs bs pc r u) :
    Run I t n cs bs pc' r u := by
  rcases r with _|a
  · contradiction
  cases a <;> try exact h
  all_goals rename_i x; cases x <;> exact h

end Aux.M20PartL
