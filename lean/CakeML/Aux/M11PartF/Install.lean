import CakeML.Aux.M11PartF.Ops3
import CakeML.Aux.M11PartF.Labels
import CakeML.Aux.M11PartF.Start
import CakeML.Aux.M12PartE.Basic

/-! Simulation of the primitive operations, part 4: `Install`, and the summary `OpSim`. -/
open Classical
noncomputable section
namespace Aux.M11PartF
open HOL bvl_to_bvi backend_common
open semanticPrimitives (Rval Rerr Rraise Rabort Rtype_error Rtimeout_error Rffi_error)
set_option maxRecDepth 4096

variable {κ φ : Type} {adj : Adj} {ok : OK}

theorem prefix_mem {α : Type} : ∀ (l1 l2 : List α) x, isPREFIX l1 l2 → x ∈ l1 → x ∈ l2
  | [], _, _, _, h => by cases h
  | _ :: _, [], _, h, _ => by simp [isPREFIX] at h
  | a :: l1, b :: l2, x, h, hx => by
    simp only [isPREFIX] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [h.1]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (prefix_mem l1 l2 x h.2 hx)

theorem sublist_mem {α : Type} : ∀ (l1 l2 : List α) x, IS_SUBLIST l1 l2 → x ∈ l2 → x ∈ l1
  | _, [], _, _, h => by cases h
  | [], _ :: _, _, h, _ => by simp [IS_SUBLIST] at h
  | a :: l1, b :: l2, x, h, hx => by
    simp only [IS_SUBLIST] at h
    rcases h with ⟨rfl,h⟩ | h
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (prefix_mem l2 l1 x h hx)
    · exact List.mem_cons_of_mem _ (sublist_mem l1 (b :: l2) x h hx)

theorem union_left {α : Type} {k : Nat} {t1 t2 : num_map α} {v : α} (h : sptree.lookup k t1 = some v) :
    sptree.lookup k (sptree.union t1 t2) = some v := by
  rw [Aux.lookup_union,h]

theorem union_right {α : Type} {k : Nat} {t1 t2 : num_map α} (h : ¬ sptree.domain t1 k) :
    sptree.lookup k (sptree.union t1 t2) = sptree.lookup k t2 := by
  rw [Aux.lookup_union]
  cases e : sptree.lookup k t1 with
  | none => rfl
  | some v => exact absurd ((Aux.domain_iff _ _).2 ⟨v,e⟩) h

theorem union_dom {α : Type} {k : Nat} {t1 t2 : num_map α} :
    sptree.domain (sptree.union t1 t2) k ↔ sptree.domain t1 k ∨ sptree.domain t2 k := by
  rw [Aux.domain_iff,Aux.domain_iff,Aux.domain_iff,Aux.lookup_union]
  cases sptree.lookup k t1 with
  | none => simp
  | some v => simp

theorem install_run {t : bviSem.state κ φ} {v1 v2 : V} {bytes data cfg k z ps cfg1}
    (h1 : bvlSem.v_to_mlstring t.refs v1 = some bytes) (h2 : bvlSem.v_to_words v2 = some data)
    (ho : t.compile_oracle 0 = (cfg,(k,z)::ps)) (hd : ∀ p ∈ (k,z)::ps, ¬ sptree.domain t.code p.1)
    (hn : (((k,z)::ps).map Prod.fst).Nodup) (hc : t.compile cfg ((k,z)::ps) = some (bytes,data,cfg1))
    (h3 : (t.compile_oracle 1).1 = cfg1) :
    bviSem.do_app .Install [v1,v2,.Number (Int.ofNat data.length)] t =
      Rval (.CodePtr k,{t with
        code := sptree.union t.code (sptree.fromAList ((k,z)::ps))
        compile_oracle := fun n => t.compile_oracle (n+1)
        ptr_eq_oracle := fun n => t.ptr_eq_oracle (n+1)}) := by
  unfold bviSem.do_app
  rw [if_pos rfl]
  unfold bviSem.do_install
  rw [ho]
  dsimp only
  rw [h1,h2]
  dsimp only
  rw [if_neg (fun h => h rfl)]
  rw [if_pos ⟨hd,hn⟩,hc]
  dsimp only
  rw [if_pos ⟨rfl,rfl,h3⟩]

/-- the relation after installing compiled code -/
theorem SR.install {b : Nat → Nat} {s : bvlSem.state (Nat × κ) φ} {t : bviSem.state κ φ} (hs : SR adj b s t)
    {cfg : Nat × κ} {p : List (Nat × Nat × bvl.exp × metadata)} {st1 : Nat} {code}
    (hco : s.compile_oracle 0 = (cfg,p)) (hcl : compile_list cfg.1 p = (code,st1))
    (hst : (s.compile_oracle 1).1.1 = st1)
    (hdis : ∀ a, sptree.domain s.code a → a ∈ p.map Prod.fst → False) (hnd : (p.map Prod.fst).Nodup) :
    (∀ q ∈ misc.append code, ¬ sptree.domain t.code q.1) ∧
    SR adj b {s with code := sptree.union s.code (sptree.fromAList p)
                     compile_oracle := misc.shift_seq 1 s.compile_oracle
                     ptr_eq_oracle := misc.shift_seq 1 s.ptr_eq_oracle}
      {t with code := sptree.union t.code (sptree.fromAList (misc.append code))
              compile_oracle := fun n => t.compile_oracle (n+1)
              ptr_eq_oracle := fun n => t.ptr_eq_oracle (n+1)} := by
  have hr := compile_list_rel hcl
  have hle := hr.le
  have hnd' := hr.nodup hnd
  have hN : ∀ n, sptree.domain t.code n → 80 ≤ n →
      if n % 4 = 1 then n < 80 + 4 * cfg.1 else n % 4 = 0 ∧ sptree.domain s.code ((n - 80) / 4) := by
    intro n h1 h2
    have := hs.names.2 n ⟨h1,h2⟩
    rw [hco] at this
    exact this
  have hfr : ∀ v ∈ (misc.append code).map Prod.fst, ¬ sptree.domain t.code v := by
    intro v hv hd
    rcases (hr.names v).1 hv with ⟨k,hk,rfl⟩ | ⟨k,rfl,h1,h2⟩
    · have := hN _ hd (by rw [nm_eq]; omega)
      rw [nm_eq] at this
      rw [if_neg (by omega)] at this
      have h3 := this.2
      rw [show (80 + 4 * k - 80) / 4 = k by omega] at h3
      exact hdis k h3 hk
    · have := hN _ hd (by rw [nm_eq]; omega)
      rw [nm_eq] at this
      rw [if_pos (by omega)] at this
      omega
  refine ⟨fun q hq => hfr _ (List.mem_map.2 ⟨q,hq,rfl⟩),?_⟩
  exact {
    inj := hs.inj
    refs := hs.refs
    ffi := hs.ffi
    global := hs.global
    clock := hs.clock
    oracle := by
      show (fun n => t.compile_oracle (n+1)) = _
      rw [hs.oracle]
      rfl
    compile := hs.compile
    allocGlobal := union_left hs.allocGlobal
    listLength := union_left hs.listLength
    fromListByte := union_left hs.fromListByte
    toListByte := union_left hs.toListByte
    sumListLength := union_left hs.sumListLength
    concatByte := union_left hs.concatByte
    names := by
      refine ⟨fun n k prog h => hs.names.1 (n+1) k prog h,?_⟩
      show ∀ n, sptree.domain (sptree.union t.code (sptree.fromAList (misc.append code))) n ∧ 80 ≤ n →
        if n % 4 = 1 then n < 80 + 4 * (s.compile_oracle 1).1.1
        else n % 4 = 0 ∧ sptree.domain (sptree.union s.code (sptree.fromAList p)) ((n - 80) / 4)
      rintro n ⟨h1,h2⟩
      rw [hst]
      rcases union_dom.1 h1 with h1 | h1
      · have := hN n h1 h2
        split
        · rename_i h4
          rw [if_pos h4] at this
          omega
        · rename_i h4
          rw [if_neg h4] at this
          exact ⟨this.1,union_dom.2 (Or.inl this.2)⟩
      · rw [mem_dom] at h1
        rcases (hr.names n).1 h1 with ⟨k,hk,rfl⟩ | ⟨k,rfl,h3,h4⟩
        · rw [nm_eq,if_neg (by omega)]
          refine ⟨by omega,union_dom.2 (Or.inr ?_)⟩
          rw [show (80 + 4 * k - 80) / 4 = k by omega,mem_dom]
          exact hk
        · rw [nm_eq,if_pos (by omega)]
          omega
    ptr := by
      show (fun n => t.ptr_eq_oracle (n+1)) = _
      rw [hs.ptr]
      rfl
    code := by
      intro name ar e md h
      by_cases hd : sptree.domain s.code name
      · obtain ⟨v,hv⟩ := (Aux.domain_iff _ _).1 hd
        have h' := (union_left (t2 := sptree.fromAList p) hv).symm.trans h
        rw [h'] at hv
        obtain ⟨n,hn⟩ := hs.code name ar e md hv
        refine ⟨n,?_⟩
        rcases hh : compile_exps n [e] with ⟨c1,aux1,n1⟩
        rw [hh] at hn
        dsimp only at hn ⊢
        refine ⟨union_left hn.1,fun q hq => ?_,hn.2.2⟩
        obtain ⟨md',h3⟩ := hn.2.1 q hq
        exact ⟨md',union_left h3⟩
      · have h' : ALOOKUP p name = some (ar,e,md) := by
          rw [← Aux.lookup_fromAList,← union_right hd]
          exact h
        obtain ⟨n0,c0,aux,n1,e1,e2,e3⟩ := list_imp p cfg.1 code st1 name ar e md hcl h'
        refine ⟨n0,?_⟩
        rw [e1]
        dsimp only
        refine ⟨?_,?_,hs.names.1 0 cfg p hco (name,ar,e,md) (Aux.ALOOKUP_some_mem _ _ _ h')⟩
        · have hm := List.mem_map_of_mem (f := Prod.fst) (Aux.ALOOKUP_some_mem _ _ _ e2)
          rw [union_right (hfr _ hm),Aux.lookup_fromAList]
          exact e2
        · intro q hq
          obtain ⟨⟨x1,x2,x3,x4⟩,hx,hxq⟩ := List.mem_map.1 (sublist_mem _ _ q e3 hq)
          subst hxq
          refine ⟨x4,?_⟩
          have hm := List.mem_map_of_mem (f := Prod.fst) hx
          rw [union_right (hfr _ hm),Aux.lookup_fromAList]
          exact Aux.M12PartE.ALOOKUP_of_mem _ hnd' _ _ hx }

theorem val_install (H : Given κ φ adj ok) : Val κ φ adj ok .Install := by
  intro c vs E t0 t s b hs hk hv hg hl ev q s2 hd
  have hd' : bvlSem.do_install (α := V) vs.reverse s = Rval (q,s2) := hd
  rcases hco : s.compile_oracle 0 with ⟨cfg,p⟩
  unfold bvlSem.do_install at hd'
  rw [hco] at hd'
  dsimp only at hd'
  split at hd'
  · rename_i x y hvs
    split at hd'
    · rename_i bytes data h1 h2
      split at hd'
      · rename_i hdd
        obtain ⟨hdis,hnd⟩ := hdd
        split at hd'
        · rename_i bs ds c1 k z ps hcomp
          split at hd'
          · rename_i heq
            obtain ⟨rfl,rfl,hc1⟩ := heq
            cases hd'
            have hvs' := rev_two hvs
            subst hvs'
            rw [hs.compile] at hcomp
            rcases hinc : compile_list cfg.1 ((k,z)::ps) with ⟨code,st1⟩
            have hinc' : compile_inc cfg.1 ((k,z)::ps) = (st1,misc.append code) := by
              simp only [compile_inc,hinc]
            simp only [backendProps.state_cc,hinc'] at hcomp
            split at hcomp
            · cases hcomp
            · rename_i bs' ds' cfg1 htc
              cases hcomp
              have hc1' : (s.compile_oracle 1).1 = (st1,cfg1) := hc1
              have ho0 : t.compile_oracle 0 = (cfg.2,misc.append code) := by
                rw [hs.oracle]
                simp only [backendProps.state_co,hco,hinc']
              have ho1 : (t.compile_oracle 1).1 = cfg1 := by
                rw [hs.oracle,backendProps.FST_state_co,hc1']
              have hdis' : ∀ a, sptree.domain s.code a → a ∈ ((k,z)::ps).map Prod.fst → False := by
                intro a h3 h4
                have := congrFun hdis a
                exact (cast this ⟨h3,h4⟩ : False)
              have hnd' := (Aux.ALL_DISTINCT_iff _).1 hnd
              obtain ⟨hfr,hsr⟩ := hs.install hco hinc (by rw [hc1']) hdis' hnd'
              have hr := compile_list_rel hinc
              have hndc := hr.nodup hnd'
              obtain ⟨z',ps',hcode⟩ : ∃ z' ps', misc.append code = (nm k,z') :: ps' := by
                obtain ⟨ar,e,md⟩ := z
                generalize misc.append code = cd at hr
                cases hr with
                | cons _ _ => exact ⟨_,_,rfl⟩
              rw [hcode] at hfr hndc htc ho0 hsr
              have hlist := option_some_spec h2
              have hlist' : bvlSem.v_to_list (adj b y) = some ((data.map bvlSem.v.Word64).map (adj b)) := by
                rw [H.vtl,hlist]; rfl
              obtain ⟨kc,hcall⟩ := len_call H hs (adj b x :: E) hlist'
              rw [List.length_map,List.length_map] at hcall
              have hrun := install_run (t := t) (v1 := adj b x) (v2 := adj b y)
                (H.mlstr b s t x bytes hs h1) (H.words b y data hlist) ho0 hfr hndc htc ho1
              refine mkOut (k := kc) ?_ hsr (fun _ _ => rfl)
              have hc2 : c.length = 2 := hl
              show bviSem.evaluate ([.Let (if c.length ≠ 2 then _ else c) _],E,_) = _
              rw [if_neg (by omega)]
              refine let_run ev ?_
              show _ = (Rval [adj b (.CodePtr k)],_)
              rw [H.eqs.code]
              exact op_run (cons_run hcall (cons_run (ev_v0 _ _ _) (ev_v1 _ _ _ _))) hrun
          · cases hd'
        · cases hd'
      · cases hd'
    · cases hd'
  · cases hd'

/-! ### all operations -/

theorem val_all (H : Given κ φ adj ok) : ∀ op, Val κ φ adj ok op := by
  intro op
  cases op with
  | Install => exact val_install H
  | Label n => exact val_label H n
  | FFI i => exact val_plain H (by simp [Plain]) fun _ => rfl
  | ThunkOp th => exact val_thunk H th
  | IntOp i =>
    cases i with
    | Const i => exact val_const H i
    | _ => exact val_plain H (by simp [Plain]) fun _ => rfl
  | WordOp w => exact val_plain H (by simp [Plain]) fun _ => rfl
  | GlobOp g =>
    cases g with
    | Global n => exact val_global H n
    | SetGlobal n => exact val_setGlobal H n
    | AllocGlobal => exact val_allocGlobal H
    | _ => exact val_plain H (by simp [Plain]) fun _ => rfl
  | BlockOp o =>
    cases o with
    | FromList n => exact val_fromList H n
    | Build ps => exact val_build H ps
    | _ => exact val_plain H (by simp [Plain]) fun _ => rfl
  | MemOp o =>
    cases o with
    | Ref => exact val_ref H
    | RefByte fl => exact val_refByte H fl
    | RefArray => exact val_refArray H
    | FromListByte => exact val_fromListByte H
    | ToListByte => exact val_toListByte H
    | ConcatByteVec => exact val_concat H
    | CopyByte fl => exact val_copyByte H fl
    | XorByte => exact val_xorByte H
    | MutCons tg i => exact val_mutCons tg i
    | UpdateCons => exact val_updateCons
    | FinaliseCons => exact val_finaliseCons
    | _ => exact val_plain H (by simp [Plain]) fun _ => rfl

theorem opSim (H : Given κ φ adj ok) : OpSim κ φ adj ok := by
  intro op c vs E t0 t s b hs hk hv hg hl ev
  refine ⟨val_all H op c vs E t0 t s b hs hk hv hg hl ev,?_⟩
  intro a hd ha
  rcases bvlProps.do_app_err op _ s _ hd with h | ⟨i,x,rfl,h⟩
  · cases h; exact absurd rfl ha
  · cases h
    exact ffi_err H.eqs hs ev hd

end Aux.M11PartF
