import CakeML.Aux.M11PartF.Ops

/-! Simulation of the primitive operations, part 2: assignment and allocation of globals, and the
operations that are compiled to calls of runtime stubs. -/
open Classical
noncomputable section
namespace Aux.M11PartF
open HOL bvl_to_bvi backend_common
open semanticPrimitives (Rval Rerr Rraise Rabort Rtype_error Rtimeout_error Rffi_error)
set_option maxRecDepth 4096

variable {κ φ : Type} {adj : Adj} {ok : OK}

theorem fupd_twice {β : Type} (f : fmap Nat β) (p : Nat) (v w : β) :
    FUPDATE (FUPDATE f (p,v)) (p,w) = FUPDATE f (p,w) := by
  cases f with
  | mk look fin =>
    unfold FUPDATE
    congr 1
    funext x
    by_cases hx : x = p <;> simp [hx]

theorem mkOut {rs : Refs} {b1 b2 : Nat → Nat} {ys : List bvi.exp} {E : List V} {t1 t2 : bviSem.state κ φ}
    {res : BVLres} {s2 : bvlSem.state (Nat × κ) φ} {k : Nat}
    (h1 : bviSem.evaluate (ys,E,bviProps.inc_clock k t1) = (mres adj b2 res,t2))
    (h2 : SR adj b2 s2 t2) (h3 : ∀ a, FDOM rs a → b1 a = b2 a) : Out adj rs b1 ys E t1 res s2 :=
  ⟨t2,b2,k,h1,h2,h3⟩

theorem option_some_spec{α : Type} {P : α → Prop} {w : α} (h : option_some P = some w) : P w := by
  unfold option_some at h
  split at h
  · rename_i hx
    cases h
    exact Classical.epsilon_spec hx
  · cases h

theorem SR.globs {b : Nat → Nat} {s : bvlSem.state (Nat × κ) φ} {t : bviSem.state κ φ} (h : SR adj b s t)
    (gs : List (Option V)) (rt : Refs) (g : Option Nat)
    (hd : ∀ k, FDOM s.refs k → FLOOKUP rt (b k) = FLOOKUP t.refs (b k))
    (h3 : ∀ p, g = some p → p ∉ IMAGE b (FDOM s.refs) ∧
      (∃ z, FLOOKUP rt p = some (.ValueArray
        (.Number (Int.ofNat (gs.length + 1)) ::
          (gs.map (fun x => misc.the (.Number 0) (x.map (adj b))) ++
            List.replicate (z - (gs.length + 1)) (.Number 0)))) ∧ gs.length + 1 ≤ z)) :
    SR adj b {s with globals := gs} {t with refs := rt, global := g} := by
  refine SR.heap h s.refs gs rt g ⟨?_,h.inj.2⟩ ?_ h3
  · intro x hx
    obtain ⟨v,hv⟩ := dom_look (h.inj.1 x hx)
    exact look_dom ((hd x hx).trans hv)
  · intro k
    have hk := h.refs k
    split
    · trivial
    all_goals
      rename_i e
      rw [e] at hk
      rw [hd k (look_dom e)]
      exact hk

theorem isEmpty_one {c : List bvi.exp} {x : V} (h : c.length = [x].length) : c.isEmpty = false := by
  cases c with
  | nil => simp at h
  | cons _ _ => rfl

theorem not_image {b : Nat → Nat} {s : Nat → Prop} {p k : Nat} (h : p ∉ IMAGE b s) (hk : s k) : b k ≠ p :=
  fun e => h ⟨k,e.symm,hk⟩

theorem val_setGlobal (H : Given κ φ adj ok) (n : Nat) : Val κ φ adj ok (.GlobOp (.SetGlobal n)) := by
  intro c vs E t0 t s b hs hk hv hg hl ev q s2 hd
  obtain ⟨p,hp⟩ := isSome_ex hg
  obtain ⟨hi,z,hz,hle⟩ := hs.global p hp
  simp only [bvlSem.do_app] at hd
  split at hd
  case h_3 =>
    rename_i n' x hop hvs
    cases hop
    split at hd
    · rename_i o hx
      cases hd
      obtain ⟨hn,-⟩ := get_global_some hx
      have hvs' := rev_one hvs
      subst hvs'
      obtain ⟨arr,harr⟩ : ∃ arr : List V, arr = (.Number (Int.ofNat (s.globals.length + 1)) ::
        (s.globals.map (fun x => misc.the (.Number 0) (x.map (adj b))) ++
          List.replicate (z - (s.globals.length + 1)) (.Number 0))) := ⟨_,rfl⟩
      rw [← harr] at hz
      refine ⟨{t with refs := FUPDATE t.refs (p,.ValueArray (LUPDATE (adj b x) (n+1) arr)), global := t.global},
        b,0,?_,?_,fun _ _ => rfl⟩
      · rw [inc0]
        show bviSem.evaluate ([.Op (.GlobOp (.SetGlobal (n+1))) c],E,t0) = _
        refine op_run ev ?_
        simp only [bviSem.do_app,bviSem.do_app_aux,reduceCtorEq,if_false,List.map_cons,List.map_nil,
          List.reverse_cons,List.reverse_nil,List.nil_append]
        rw [hp]
        dsimp only
        rw [hz]
        dsimp only
        rw [if_pos (by rw [harr]; simp only [List.length_cons,List.length_append,List.length_map]; omega)]
        dsimp only
        rw [H.eqs.unit]
      · refine hs.globs (LUPDATE (some x) n s.globals) _ t.global ?_ ?_
        · intro k hk'
          rw [look_upd,if_neg (not_image hi hk')]
        · intro p' hp'
          rw [hp] at hp'
          cases hp'
          refine ⟨hi,z,?_,?_⟩
          · rw [look_upd,if_pos rfl,harr,Aux.LUPDATE_eq,Aux.LUPDATE_eq,List.length_set,List.set_cons_succ,
              List.set_append_left _ _ (by simpa using hn),List.map_set]
            rfl
          · rw [Aux.LUPDATE_eq,List.length_set]; exact hle
    · cases hd
  all_goals first | contradiction | (cases hd; done) | (rename_i h _; cases h)

theorem val_allocGlobal (H : Given κ φ adj ok) : Val κ φ adj ok (.GlobOp .AllocGlobal) := by
  intro c vs E t0 t s b hs hk hv hg hl ev q s2 hd
  obtain ⟨p,hp⟩ := isSome_ex hg
  obtain ⟨hi,z,hz,hle⟩ := hs.global p hp
  simp only [bvlSem.do_app] at hd
  split at hd
  case h_4 =>
    rename_i i hop hvs
    split at hd
    · cases hd
    rename_i hi0
    cases hd
    obtain ⟨k,rfl⟩ : ∃ m : Nat, i = m := ⟨i.toNat,by omega⟩
    rw [num_nat]
    have hvs' := rev_one hvs
    subst hvs'
    obtain ⟨p1,ck,extra,hp1,hle2,hrun⟩ := H.allocCode t p s.globals.length _ k ⟨hz,by
      simp only [List.length_append,List.length_map]; omega,hp⟩
    simp only [List.length_append,List.length_map,List.length_replicate] at hle2
    have hcall := stub_call (k0 := 0) (E := E) (args := c) (t := t0) (by rw [inc0]; exact ev) hs.allocGlobal rfl
      (by rw [List.map_cons,List.map_nil,H.eqs.num]; exact hrun)
    have hu : (Rval [bvlSem.Unit] : bviSem.bvi_result) = mres adj b (Rval [bvlSem.Unit]) := by
      show _ = Rval [adj b bvlSem.Unit]
      rw [H.eqs.unit]
    rw [hu] at hcall
    refine mkOut hcall ?_ (fun _ _ => rfl)
    · refine hs.globs (s.globals ++ REPLICATE k none) _ (some p1) ?_ ?_
      · intro j hj
        have e1 := not_image hi hj
        have e2 : b j ≠ p1 := by
          intro e
          by_cases hpp : p1 = p
          · exact e1 (e.trans hpp)
          · exact hp1 hpp (e ▸ hs.inj.1 j hj)
        rw [look_upd,if_neg e2,look_upd,if_neg e1]
      · intro p' hp'
        cases hp'
        refine ⟨?_,z+extra,?_,?_⟩
        · by_cases hpp : p1 = p
          · rw [hpp]; exact hi
          · rintro ⟨j,e,hj⟩
            exact hp1 hpp (e ▸ hs.inj.1 j hj)
        · rw [look_upd,if_pos rfl,Aux.REPLICATE_eq,List.length_append,List.length_replicate,List.map_append,
            List.map_replicate,List.cons_append,List.append_assoc,List.append_assoc]
          have er : List.replicate (z - (s.globals.length + 1)) (bvlSem.v.Number 0) ++ List.replicate extra (.Number 0) =
              List.replicate k (.Number 0) ++ List.replicate (z + extra - (s.globals.length + k + 1)) (.Number 0) := by
            rw [List.replicate_append_replicate,List.replicate_append_replicate,
              show z - (s.globals.length + 1) + extra = k + (z + extra - (s.globals.length + k + 1)) by omega]
          rw [er]
          rfl
        · rw [Aux.REPLICATE_eq,List.length_append,List.length_replicate]; omega
  all_goals first | contradiction | (cases hd; done) | (rename_i h _; cases h)

theorem stub_call0 {args : List bvi.exp} {E us : List V} {t t1 t2 : bviSem.state κ φ} {k L n : Nat} {x md} {r}
    (h : bviSem.evaluate (args,E,t) = (Rval us,t1))
    (hl : sptree.lookup L t1.code = some (n,x,md)) (hn : us.length = n)
    (hx : bviSem.evaluate ([x],us,bviProps.inc_clock k t1) = (Rval r,t2)) :
    bviSem.evaluate ([.Call 0 (some L) args none],E,bviProps.inc_clock (0+(1+k)) t) = (Rval r,t2) :=
  stub_call (k0 := 0) (by rw [inc0]; exact h) hl hn hx

/-- the call that computes the length of a list -/
theorem len_call (H : Given κ φ adj ok) {b : Nat → Nat} {s : bvlSem.state (Nat × κ) φ} {t : bviSem.state κ φ}
    (hs : SR adj b s t) {lv : V} {vs : List V} (E : List V) (h : bvlSem.v_to_list lv = some vs) :
    ∃ k, bviSem.evaluate ([.Call 0 (some ListLength_location) [.Var 0,.Op (.IntOp (.Const 0)) [],.Var 0] none],
      lv::E,bviProps.inc_clock k t) = (Rval [.Number (Int.ofNat vs.length)],t) := by
  obtain ⟨k,hk⟩ := H.listLen t lv vs ⟨⟨_,hs.listLength⟩,h⟩
  exact ⟨_,stub_call0 (cons_run (ev_v0 _ _ _)
    (cons_run (small_const (i := 0) (by omega) _ _) (ev_v0 _ _ _))) (by exact hs.listLength) rfl hk⟩

theorem vtl_num (H : Given κ φ adj ok) (b : Nat → Nat) (ns : List Nat) :
    (ns.map (fun n => bvlSem.v.Number (Int.ofNat n))).map (adj b) = ns.map (fun n => bvlSem.v.Number (Int.ofNat n)) := by
  rw [List.map_map]
  exact List.map_congr_left fun n _ => H.eqs.num _ _

theorem val_fromList (H : Given κ φ adj ok) (n : Nat) : Val κ φ adj ok (.BlockOp (.FromList n)) := by
  intro c vs E t0 t s b hs hk hv hg hl ev q s2 hd
  simp only [bvlSem.do_app] at hd
  split at hd
  case h_10 =>
    rename_i n' lv hop hvs
    cases hop
    split at hd
    · rename_i ws hw
      cases hd
      have hvs' := rev_one hvs
      subst hvs'
      have hc := isEmpty_one hl
      have hw' : bvlSem.v_to_list (adj b lv) = some (ws.map (adj b)) := by rw [H.vtl,hw]; rfl
      obtain ⟨k,hcall⟩ := len_call H hs E hw'
      refine ⟨t,b,k,?_,hs,fun _ _ => rfl⟩
      simp only [compile_op,hc,Bool.false_eq_true,if_false]
      refine let_run ev ?_
      refine op_run (cons_run (ev_v0 _ _ _) hcall) ?_
      simp only [bviSem.do_app,bviSem.do_app_aux,reduceCtorEq,if_false,List.reverse_cons,List.reverse_nil,
        List.nil_append,List.cons_append]
      rw [hw']
      dsimp only
      rw [if_pos rfl,H.eqs.block]
    · cases hd
  all_goals first | contradiction | (cases hd; done) | (rename_i h _; cases h) | (rename_i h; cases h)

/-- allocation of a byte array filled with zeros -/
theorem refbyte_run {E : List V} {t0 t : bviSem.state κ φ} {x : bvi.exp} {n : Nat} {fl : Prop}
    (h : bviSem.evaluate ([x],E,t0) = (Rval [.Number (Int.ofNat n)],t)) :
    bviSem.evaluate ([.Op (.MemOp (.RefByte fl)) [.Op (.IntOp (.Const 0)) [],x]],E,t0) =
      (Rval [.RefPtr True (LEAST (fun p => ¬ FDOM t.refs p))],
        {t with refs := FUPDATE t.refs (LEAST (fun p => ¬ FDOM t.refs p),
          .ByteArray fl (List.replicate n (i2w 0)))}) := by
  refine op_run (cons_run (small_const (i := 0) (by omega) _ _) h) ?_
  simp only [bviSem.do_app,bviSem.do_app_aux,reduceCtorEq,if_false,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.cons_append]
  rw [if_pos ⟨by simp,⟨(0 : word8),by simp [w2n]⟩⟩]
  rfl

theorem upd_agree {s : Refs} (b : Nat → Nat) {p q : Nat} (hp : ¬ FDOM s p) :
    ∀ a, FDOM s a → b a = UPDATE p q b a := by
  intro a ha
  unfold UPDATE
  rw [if_neg (by rintro rfl; exact hp ha)]

theorem upd_self (b : Nat → Nat) (p q : Nat) : UPDATE p q b p = q := by
  unfold UPDATE; rw [if_pos rfl]

theorem val_fromListByte (H : Given κ φ adj ok) : Val κ φ adj ok (.MemOp .FromListByte) := by
  intro c vs E t0 t s b hs hk hv hg hl ev q s2 hd
  simp only [bvlSem.do_app] at hd
  split at hd
  case h_13 =>
    rename_i lv hop hvs
    split at hd
    · rename_i ns hn
      obtain ⟨hn1,hn2⟩ := option_some_spec hn
      cases hd
      have hvs' := rev_one hvs
      subst hvs'
      have hc := isEmpty_one hl
      have hw' : bvlSem.v_to_list (adj b lv) = some (ns.map (fun n => bvlSem.v.Number (Int.ofNat n))) := by
        rw [H.vtl,hn1]; exact congrArg some (vtl_num H b ns)
      obtain ⟨k,hcall⟩ := len_call H hs E hw'
      rw [List.length_map] at hcall
      have hr := refbyte_run (fl := True) hcall
      obtain ⟨k2,hrun⟩ := H.fromList (LEAST (fun p => ¬ FDOM t.refs p)) True True (adj b lv) ns 0
        (List.replicate ns.length (i2w 0))
        {t with refs := FUPDATE t.refs (LEAST (fun p => ¬ FDOM t.refs p),
          .ByteArray True (List.replicate ns.length (i2w 0)))}
        ⟨hw',by simp,⟨_,hs.fromListByte⟩,hn2,by rw [look_upd,if_pos rfl],by simp⟩
      have hall := stub_call (cons_run (ev_v0 _ _ _) (cons_run (small_const (i := 0) (by omega) _ _) hr))
        (by exact hs.fromListByte) rfl hrun
      apply mkOut (h2 := H.addBytes b s t _ _ True (ns.map n2w) hs hk (fresh _) (fresh _))
        (h3 := upd_agree b (fresh _))
      · simp only [compile_op,hc,Bool.false_eq_true,if_false]
        refine let_run ev (hall.trans ?_)
        dsimp only
        rw [fupd_twice]
        show _ = (Rval [adj _ (.RefPtr True (LEAST (fun p => ¬ FDOM s.refs p)))],_)
        rw [H.eqs.ref,upd_self]
        rfl
    · cases hd
  all_goals first | contradiction | (cases hd; done) | (rename_i h _; cases h) | (rename_i h; cases h)

theorem val_toListByte (H : Given κ φ adj ok) : Val κ φ adj ok (.MemOp .ToListByte) := by
  intro c vs E t0 t s b hs hk hv hg hl ev q s2 hd
  simp only [bvlSem.do_app] at hd
  split at hd
  case h_14 =>
    rename_i l p hop hvs
    split at hd
    · rename_i fl bs hp
      cases hd
      have hvs' := rev_one hvs
      subst hvs'
      have hc := isEmpty_one hl
      have hq := hs.refs p
      rw [hp] at hq
      dsimp only at hq
      obtain ⟨k,hrun⟩ := H.toList fl l bs [] (b p) t ⟨⟨_,hs.toListByte⟩,by rw [List.append_nil]; exact hq⟩
      have e1 : ∀ E, bviSem.evaluate ([.Op (.BlockOp (.Cons 0)) []],E,t) = (Rval [.Block 0 []],t) := by
        intro E
        refine op_run (ev_nil _ _) ?_
        simp only [bviSem.do_app,bviSem.do_app_aux,reduceCtorEq,if_false,bvlSem.do_app]
        rfl
      have e2 : ∀ E, bviSem.evaluate ([.Op (.MemOp .LengthByte) [.Var 0]],.RefPtr l (b p) :: E,t) =
          (Rval [.Number (Int.ofNat bs.length)],t) := by
        intro E
        refine op_run (ev_v0 _ _ _) ?_
        simp only [bviSem.do_app,bviSem.do_app_aux,reduceCtorEq,if_false,bvlSem.do_app,List.reverse_cons,
          List.reverse_nil,List.nil_append]
        rw [show (bviSem.bvi_to_bvl t).refs = t.refs from rfl,hq]
        rfl
      have hall := stub_call0 (E := .RefPtr l (b p) :: E)
        (cons_run (e1 _) (cons_run (e2 _) (ev_v0 _ _ _)))
        (by exact hs.toListByte) rfl hrun
      apply mkOut (k := 0+(1+k)) (h2 := hs) (h3 := fun _ _ => rfl)
      · simp only [compile_op,hc,Bool.false_eq_true,if_false]
        refine let_run ev ?_
        rw [List.map_cons,List.map_nil,H.eqs.ref]
        refine hall.trans ?_
        rw [List.append_nil,fupd_id hq]
        show _ = (Rval [adj b (bvlSem.list_to_v (bs.map (fun x => .Number (w2n x : Int))))],t)
        rw [← H.ltv,List.map_nil,List.append_nil,List.map_map]
        congr 4
        exact List.map_congr_left fun x _ => (H.eqs.num _ _).symm
    · cases hd
  all_goals first | contradiction | (cases hd; done) | (rename_i h _; cases h) | (rename_i h; cases h)

theorem val_concat (H : Given κ φ adj ok) : Val κ φ adj ok (.MemOp .ConcatByteVec) := by
  intro c vs E t0 t s b hs hk hv hg hl ev q s2 hd
  simp only [bvlSem.do_app] at hd
  split at hd
  case h_12 =>
    rename_i lv hop hvs
    split at hd
    · rename_i wss hw
      obtain ⟨ps,hp1,hp2⟩ := option_some_spec hw
      cases hd
      have hvs' := rev_one hvs
      subst hvs'
      have hc := isEmpty_one hl
      have hw' : bvlSem.v_to_list (adj b lv) = some ((ps.map b).map (bvlSem.v.RefPtr True)) := by
        rw [H.vtl,hp1]
        show some _ = some _
        rw [List.map_map,List.map_map]
        congr 1
        exact List.map_congr_left fun p _ => H.eqs.ref _ _ _
      have hl' : (ps.map b).map (FLOOKUP t.refs) = wss.map (fun ws => some (bvlSem.ref.ByteArray True ws)) := by
        have : ∀ (ps : List Nat) (wss : List (List word8)),
            ps.map (FLOOKUP s.refs) = wss.map (some ∘ bvlSem.ref.ByteArray True) →
            (ps.map b).map (FLOOKUP t.refs) = wss.map (fun ws => some (bvlSem.ref.ByteArray True ws)) := by
          intro ps
          induction ps with
          | nil => intro wss h; cases wss with
            | nil => rfl
            | cons _ _ => simp at h
          | cons p ps ih =>
            intro wss h
            cases wss with
            | nil => simp at h
            | cons w wss =>
              simp only [List.map_cons,List.cons.injEq] at h
              simp only [List.map_cons]
              have hq := hs.refs p
              rw [h.1] at hq
              dsimp only [Function.comp] at hq
              rw [hq,ih wss h.2]
        exact this ps wss hp2
      have hnot : ¬ LEAST (fun p => ¬ FDOM t.refs p) ∈ ps.map b := by
        intro hm
        have h1 := List.mem_map_of_mem (f := FLOOKUP t.refs) hm
        rw [hl'] at h1
        obtain ⟨w,-,hw⟩ := List.mem_map.1 h1
        exact fresh _ (look_dom hw.symm)
      obtain ⟨k,hsum⟩ := H.sumList t (adj b lv) (ps.map b) wss 0 ⟨⟨_,hs.sumListLength⟩,hw',hl'⟩
      rw [Nat.zero_add] at hsum
      have hcall := stub_call0 (t := t) (cons_run (ev_v0 (adj b lv) E _)
        (small_const (i := 0) (by omega) _ _)) (by exact hs.sumListLength) rfl hsum
      have hr := refbyte_run (fl := True) hcall
      obtain ⟨k2,hrun⟩ := H.concat (LEAST (fun p => ¬ FDOM t.refs p)) True (adj b lv) (ps.map b) wss
        {t with refs := FUPDATE t.refs (LEAST (fun p => ¬ FDOM t.refs p),
          .ByteArray True (List.replicate wss.flatten.length (i2w 0)))} []
        (List.replicate wss.flatten.length (i2w 0)) 0
        ⟨⟨_,hs.sumListLength⟩,⟨_,hs.concatByte⟩,hw',hnot,by
          rw [← hl']
          refine List.map_congr_left fun p hp => ?_
          rw [look_upd,if_neg (by rintro rfl; exact hnot hp)],by rw [look_upd,if_pos rfl]; rfl,rfl,by simp⟩
      have hall := stub_call (cons_run (ev_v0 _ _ _) (cons_run (small_const (i := 0) (by omega) _ _) hr))
        (by exact hs.concatByte) rfl hrun
      apply mkOut (h2 := H.addBytes b s t _ _ True wss.flatten hs hk (fresh _) (fresh _))
        (h3 := upd_agree b (fresh _))
      · simp only [compile_op,hc,Bool.false_eq_true,if_false]
        refine let_run ev (hall.trans ?_)
        dsimp only
        rw [fupd_twice]
        show _ = (Rval [adj _ (.RefPtr True (LEAST (fun p => ¬ FDOM s.refs p)))],_)
        rw [H.eqs.ref,upd_self]
        rfl
    · cases hd
  all_goals first | contradiction | (cases hd; done) | (rename_i h _; cases h) | (rename_i h; cases h)

end Aux.M11PartF
