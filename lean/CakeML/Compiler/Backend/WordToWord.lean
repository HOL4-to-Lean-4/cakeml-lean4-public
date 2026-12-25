import CakeML.Compiler.Backend.WordAlloc
import CakeML.Compiler.Backend.WordRemove
import CakeML.Compiler.Backend.WordUnreach
import CakeML.Compiler.Backend.WordSimp
import CakeML.Compiler.Backend.WordCse
import CakeML.Compiler.Backend.WordCopy
import CakeML.Compiler.Backend.WordInst

open Classical
noncomputable section
namespace word_to_word
open HOL wordLang word_alloc word_remove word_unreach word_simp word_cse word_copy word_inst asm

/- HOL4: config = <| reg_alg : num; col_oracle : (num num_map) option list |> -/
structure config where
  reg_alg : Nat
  col_oracle : List (Option (HOL.num_map Nat))
  deriving Inhabited

/- HOL4: config_size (config a0 a1) = 1 + (a0 + list_size (option_size (spt_size (λx. x))) a1) -/
def config_size (s : config) : Nat :=
  1 + (s.reg_alg + HOL.list_size (HOL.option_size (sptree.spt_size id)) s.col_oracle)

/- HOL4: config_CASE (config a0 a1) f = f a0 a1 -/
def config_CASE {α : Type} (s : config)
    (f : Nat → List (Option (HOL.num_map Nat)) → α) : α :=
  f s.reg_alg s.col_oracle

private abbrev config_repr := Nat × List (Option (HOL.num_map Nat))

/- HOL4: (∀a. config_ABS (config_REP a) = a) /\
  ∀r. (λx. T) r ⇔ config_REP (config_ABS r) = r -/
opaque config_bij : HOL.Aux.DatatypeBijection config_repr config := {
  abs := fun (n,l) => ⟨n,l⟩
  rep := fun s => (s.reg_alg,s.col_oracle)
  abs_rep := by intro s; cases s; rfl
  rep_abs := by intro r; rcases r with ⟨n,l⟩; rfl
}

/- HOL4: word_to_word$config_ABS -/
def config_ABS := config_bij.abs
/- HOL4: word_to_word$config_REP -/
def config_REP := config_bij.rep
/- HOL4: config_CONS = config_ABS -/
abbrev config_CONS := config_ABS

/- HOL4: word_to_word$recordtype.config -/
abbrev recordtype.config := config.mk
namespace recordtype.config.seldef
/- HOL4: (config n l).reg_alg = n -/
abbrev reg_alg := word_to_word.config.reg_alg
/- HOL4: (config n l).col_oracle = l -/
abbrev col_oracle := word_to_word.config.col_oracle
/- HOL4: config n l with reg_alg updated_by f = config (f n) l -/
def reg_alg_fupd (f : Nat → Nat) (s : word_to_word.config) := {s with reg_alg := f s.reg_alg}
/- HOL4: config n l with col_oracle updated_by f = config n (f l) -/
def col_oracle_fupd (f : List (Option (HOL.num_map Nat)) → List (Option (HOL.num_map Nat)))
    (s : word_to_word.config) := {s with col_oracle := f s.col_oracle}
end recordtype.config.seldef

/- HOL4: compile_single bits two_reg_arith reg_count alg c ((name_num,arg_count,prog,md),col_opt) = ... -/
def compile_single {α : Type} (bits : Nat) (twoReg : Prop) (regCount alg : Nat) (c : asm.asm_config)
    (p : (Nat × Nat × wordLang.prog × α) × Option (HOL.num_map Nat)) : Nat × Nat × wordLang.prog × α :=
  let ((nameNum,argCount,prog,md), colOpt) := p
  let prog := word_simp.compile_exp bits prog
  let instProg := word_inst.inst_select bits c (max_var bits prog + 1) prog
  let ssaProg := full_ssa_cc_trans bits argCount instProg
  let rmSsa := remove_dead_prog bits ssaProg
  let cse := word_cse.word_common_subexp_elim rmSsa
  let cp := word_copy.copy_prop cse
  let two := word_inst.three_to_two_reg_prog twoReg cp
  let unreach := word_unreach.remove_unreach two
  let rm := remove_dead_prog bits unreach
  (nameNum,argCount,word_alloc bits nameNum c alg regCount rm colOpt,md)

/- HOL4: full_compile_single bits two_reg_arith reg_count alg c p =
  let (...) = compile_single ... p in (name_num,arg_count,remove_must_terminate reg_prog,md) -/
def full_compile_single {α : Type} (bits : Nat) (twoReg : Prop) (regCount alg : Nat) (c : asm.asm_config)
    (p : (Nat × Nat × wordLang.prog × α) × Option (HOL.num_map Nat)) : Nat × Nat × wordLang.prog × α :=
  let (n,a,prog,md) := compile_single bits twoReg regCount alg c p
  (n,a,word_remove.remove_must_terminate prog,md)

/- HOL4: next_n_oracle n col = if n ≤ LENGTH col then (TAKE n col,DROP n col)
  else (REPLICATE n NONE,[]) -/
def next_n_oracle (n : Nat) (col : List (Option (HOL.num_map Nat))) :
    List (Option (HOL.num_map Nat)) × List (Option (HOL.num_map Nat)) :=
  if n ≤ col.length then (col.take n, col.drop n) else (List.replicate n none, [])

/- HOL4: compile word_conf asm_conf progs = ... -/
def compile {α : Type} (wordConf : config) (asmConf : asm.asm_config)
    (progs : List (Nat × Nat × wordLang.prog × α)) :
    List (Option (HOL.num_map Nat)) × List (Nat × Nat × wordLang.prog × α) :=
  let bits := asm.isa_bits asmConf
  let regCount := asmConf.reg_count - (5 + asmConf.avoid_regs.length)
  let (oracles,col) := next_n_oracle progs.length wordConf.col_oracle
  (col, (progs.zip oracles).map (full_compile_single bits asmConf.two_reg_arith regCount wordConf.reg_alg asmConf))

/- HOL4: full_compile_single_for_eval has the same compilation pipeline with empty_ffi markers -/
def full_compile_single_for_eval {α : Type} (bits : Nat) (twoReg : Prop) (regCount alg : Nat) (c : asm.asm_config)
    (p : (Nat × Nat × wordLang.prog × α) × Option (HOL.num_map Nat)) :=
  full_compile_single bits twoReg regCount alg c p

/- HOL4: full_compile_single bits two_reg_arith reg_count alg c p = full_compile_single_for_eval bits two_reg_arith reg_count alg c p -/
theorem full_compile_single_for_eval_eq {α : Type} (bits : Nat) (two_reg_arith : Prop) (reg_count alg : Nat) (c : asm.asm_config) (p : (Nat × Nat × wordLang.prog × α) × Option (HOL.num_map Nat)) :
    full_compile_single bits two_reg_arith reg_count alg c p = full_compile_single_for_eval bits two_reg_arith reg_count alg c p := by rfl
end word_to_word

namespace Aux.M12PartH
open word_to_word word_alloc

theorem next_oracle_length (n : Nat) (col : List (Option (HOL.num_map Nat))) :
    (next_n_oracle n col).1.length = n := by
  unfold next_n_oracle
  split <;> simp_all

theorem compile_pipeline {α : Type} (bits : Nat) (two : Prop) (regs alg : Nat) (c : asm.asm_config)
    (ps : List (Nat × Nat × wordLang.prog × α)) (os : List (Option (HOL.num_map Nat)))
    (h : ps.length = os.length) :
    (ps.zip os).map (full_compile_single bits two regs alg c) =
      let names := ps.map (fun x => x.1)
      let args := ps.map (fun x => x.2.1)
      let progs := ps.map (fun x => x.2.2.1)
      let mds := ps.map (fun x => x.2.2.2)
      let simp_ps := progs.map (word_simp.compile_exp bits)
      let inst_ps := simp_ps.map (fun p => word_inst.inst_select bits c (wordLang.max_var bits p + 1) p)
      let ssa_ps := List.zipWith (fun a p => full_ssa_cc_trans bits a p) args inst_ps
      let rm_ssa_ps := ssa_ps.map (remove_dead_prog bits)
      let cse_ps := rm_ssa_ps.map word_cse.word_common_subexp_elim
      let cp_ps := cse_ps.map word_copy.copy_prop
      let two_ps := cp_ps.map (word_inst.three_to_two_reg_prog two)
      let unreach_ps := two_ps.map word_unreach.remove_unreach
      let dead_ps := unreach_ps.map (remove_dead_prog bits)
      let reg_ps := List.zipWith (fun co p => word_alloc bits p.1 c alg regs p.2 co)
        os (List.zip names dead_ps)
      let rmt_ps := reg_ps.map word_remove.remove_must_terminate
      List.zip names (List.zip args (List.zip rmt_ps mds)) := by
  induction ps generalizing os with
  | nil => cases os <;> simp_all
  | cons p ps ih =>
    cases os with
    | nil => simp_all
    | cons o os =>
      simp only [List.length_cons, Nat.add_left_inj] at h
      simpa only [List.zip_cons_cons, List.map_cons, List.zipWith_cons_cons,
        List.cons.injEq, full_compile_single, compile_single, true_and] using ih os h

end Aux.M12PartH

namespace word_to_word
open HOL wordLang word_alloc word_remove word_unreach word_simp word_cse word_copy word_inst asm

/- HOL4: compile word_conf asm_conf progs =
  (let
     bits = isa_bits asm_conf;
     (two_reg_arith,reg_count) = (asm_conf.two_reg_arith,asm_conf.reg_count − (5 + LENGTH asm_conf.avoid_regs));
     (n_oracles,col) = next_n_oracle (LENGTH progs) word_conf.col_oracle;
     alg = word_conf.reg_alg;
     names = MAP (λ(w,x,y,z). w) progs;
     args = MAP (λ(w,x,y,z). x) progs;
     ps = MAP (λ(w,x,y,z). y) progs;
     mds = MAP (λ(w,x,y,z). z) progs;
     simp_ps = MAP (compile_exp bits) ps;
     _0 = empty_ffi «finished: word_simp»;
     inst_ps = MAP (λp. inst_select bits asm_conf (max_var bits p + 1) p) simp_ps;
     _1 = empty_ffi «finished: word_inst»;
     ssa_ps = MAP2 (λa p. full_ssa_cc_trans bits a p) args inst_ps;
     _2 = empty_ffi «finished: word_ssa»;
     rm_ssa_ps = MAP (remove_dead_prog bits) ssa_ps;
     _3 = empty_ffi «finished: word_remove_dead after word_ssa»;
     cse_ps = MAP word_common_subexp_elim rm_ssa_ps;
     _4 = empty_ffi «finished: word_cse»;
     cp_ps = MAP copy_prop cse_ps;
     _5 = empty_ffi «finished: word_copy»;
     two_ps = MAP (three_to_two_reg_prog two_reg_arith) cp_ps;
     _6 = empty_ffi «finished: word_two_reg»;
     unreach_ps = MAP remove_unreach two_ps;
     _7 = empty_ffi «finished: word_unreach»;
     dead_ps = MAP (remove_dead_prog bits) unreach_ps;
     _8 = empty_ffi «finished: word_remove_dead»;
     reg_ps = MAP2 (λc (n,p). word_alloc bits n asm_conf alg reg_count p c) n_oracles (ZIP (names,dead_ps));
     _9 = empty_ffi «finished: word_alloc»;
     rmt_ps = MAP remove_must_terminate reg_ps;
     _10 = empty_ffi «finished: word_remove»
   in
     (col,ZIP (names,ZIP (args,ZIP (rmt_ps,mds))))) -/
theorem compile_alt {α : Type} (word_conf : config) (asm_conf : asm.asm_config)
    (progs : List (Nat × Nat × wordLang.prog × α)) :
    compile word_conf asm_conf progs =
      let bits := asm.isa_bits asm_conf
      let two_reg_arith := asm_conf.two_reg_arith
      let reg_count := asm_conf.reg_count - (5 + asm_conf.avoid_regs.length)
      let (n_oracles,col) := next_n_oracle progs.length word_conf.col_oracle
      let alg := word_conf.reg_alg
      let names := progs.map (fun x => x.1)
      let args := progs.map (fun x => x.2.1)
      let ps := progs.map (fun x => x.2.2.1)
      let mds := progs.map (fun x => x.2.2.2)
      let simp_ps := ps.map (word_simp.compile_exp bits)
      let inst_ps := simp_ps.map (fun p => word_inst.inst_select bits asm_conf (wordLang.max_var bits p + 1) p)
      let ssa_ps := List.zipWith (fun a p => full_ssa_cc_trans bits a p) args inst_ps
      let rm_ssa_ps := ssa_ps.map (remove_dead_prog bits)
      let cse_ps := rm_ssa_ps.map word_cse.word_common_subexp_elim
      let cp_ps := cse_ps.map word_copy.copy_prop
      let two_ps := cp_ps.map (word_inst.three_to_two_reg_prog two_reg_arith)
      let unreach_ps := two_ps.map word_unreach.remove_unreach
      let dead_ps := unreach_ps.map (remove_dead_prog bits)
      let reg_ps := List.zipWith (fun c p => word_alloc bits p.1 asm_conf alg reg_count p.2 c)
        n_oracles (List.zip names dead_ps)
      let rmt_ps := reg_ps.map word_remove.remove_must_terminate
      (col, List.zip names (List.zip args (List.zip rmt_ps mds))) := by
  unfold compile
  generalize ho : next_n_oracle progs.length word_conf.col_oracle = pair
  rcases pair with ⟨os, col⟩
  have hlen := Aux.M12PartH.next_oracle_length progs.length word_conf.col_oracle
  rw [ho] at hlen
  dsimp only
  congr 1
  exact Aux.M12PartH.compile_pipeline _ _ _ _ _ progs os hlen.symm

end word_to_word
