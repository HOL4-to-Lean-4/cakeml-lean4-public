import CakeML.Aux.M11PartF.Ops2

/-! Simulation of the primitive operations, part 3: references, byte arrays, thunks and constants. -/
open Classical
noncomputable section
namespace Aux.M11PartF
open HOL bvl_to_bvi backend_common
open semanticPrimitives (Rval Rerr Rraise Rabort Rtype_error Rtimeout_error Rffi_error)
set_option maxRecDepth 4096

variable {κ φ : Type} {adj : Adj} {ok : OK}

theorem rev_three {vs : List V} {x y z : V} (h : vs.reverse = [x,y,z]) : vs = [z,y,x] := by
  have := congrArg List.reverse h
  simpa using this

/-- a primitive operation of BVI that is the one of BVL -/
theorem bvi_app {op : closLang.op} {us : List V} {t : bviSem.state κ φ} {q : V} {r}
    (hi : op ≠ .Install) (h1 : bviSem.do_app_aux op us t = some none)
    (h2 : bvlSem.do_app op us (bviSem.bvi_to_bvl t) = Rval (q,r)) :
    bviSem.do_app op us t = Rval (q,bviSem.bvl_to_bvi r t) := by
  unfold bviSem.do_app
  rw [if_neg hi,h1]
  dsimp only
  rw [h2]

theorem addVals (H : Given κ φ adj ok) {b : Nat → Nat} {s : bvlSem.state (Nat × κ) φ} {t : bviSem.state κ φ}
    {pp qq : Nat} {vs : List V} (hs : SR adj b s t) (hk : SOK ok s) (hp : ¬ FDOM s.refs pp) (hq : ¬ FDOM t.refs qq)
    (hv : ∀ v ∈ vs, ok s.refs v) :
    SR adj (UPDATE pp qq b) {s with refs := FUPDATE s.refs (pp,.ValueArray vs)}
      {t with refs := FUPDATE t.refs (qq,.ValueArray (vs.map (adj b)))} := by
  have h1 := H.addBytes b s t pp qq True [] hs hk hp hq
  have h2 := H.updVals _ _ _ pp vs h1 ((dom_upd _ _ _ _).2 (Or.inl rfl))
  dsimp only at h2
  rw [fupd_twice,upd_self,fupd_twice,← H.eqs.adj_map (upd_agree b hp) hv] at h2
  exact h2

theorem val_ref (H : Given κ φ adj ok) : Val κ φ adj ok (.MemOp .Ref) := by
  intro c vs E t0 t s b hs hk hv hg hl ev q s2 hd
  have hd' : (Rval (.RefPtr True (LEAST (fun p => ¬ FDOM s.refs p)),
      {s with refs := FUPDATE s.refs (LEAST (fun p => ¬ FDOM s.refs p),.ValueArray vs.reverse)}) :
        semanticPrimitives.result (V × bvlSem.state (Nat × κ) φ) V) = Rval (q,s2) := by
    rw [← hd]
    cases vs.reverse <;> rfl
  cases hd'
  have hv' : ∀ v ∈ vs.reverse, ok s.refs v := fun v hm => hv v (List.mem_reverse.1 hm)
  refine mkOut (k := 0) ?_ (addVals H hs hk (fresh s.refs) (fresh t.refs) hv') (upd_agree b (fresh _))
  rw [inc0]
  show bviSem.evaluate ([.Op (.MemOp .Ref) c],E,t0) =
    (Rval [adj _ (.RefPtr True (LEAST (fun p => ¬ FDOM s.refs p)))],_)
  rw [H.eqs.ref,upd_self]
  refine op_run ev ?_
  rw [← List.map_reverse]
  refine bvi_app (r := {bviSem.bvi_to_bvl t with refs := FUPDATE t.refs (LEAST (fun p => ¬ FDOM t.refs p),
    .ValueArray (vs.reverse.map (adj b)))}) (by intro h; cases h) (by cases vs.reverse <;> rfl) ?_
  cases vs.reverse <;> rfl

theorem val_refArray (H : Given κ φ adj ok) : Val κ φ adj ok (.MemOp .RefArray) := by
  intro c vs E t0 t s b hs hk hv hg hl ev q s2 hd
  cases hvs : vs.reverse with
  | nil => rw [hvs] at hd; cases hd
  | cons a l =>
  rw [hvs] at hd
  cases a with
  | Number i =>
    match l, hvs, hd with
    | [], _, hd => cases hd
    | [x], hvs, hd =>
      have hd' : (if 0 ≤ i then Rval (.RefPtr True (LEAST (fun p => ¬ FDOM s.refs p)),
          {s with refs := FUPDATE s.refs (LEAST (fun p => ¬ FDOM s.refs p),.ValueArray (REPLICATE (Num i) x))})
          else bvlSem.Error : semanticPrimitives.result (V × bvlSem.state (Nat × κ) φ) V) = Rval (q,s2) := hd
      split at hd'
      · rename_i hi
        cases hd'
        have hvs' := rev_two hvs
        subst hvs'
        have hv' : ∀ v ∈ REPLICATE (Num i) x, ok s.refs v := by
          intro v hm
          rw [Aux.REPLICATE_eq] at hm
          rw [List.eq_of_mem_replicate hm]
          exact hv x (by simp)
        have hr := addVals H hs hk (fresh s.refs) (fresh t.refs) hv'
        rw [Aux.REPLICATE_eq,List.map_replicate,← Aux.REPLICATE_eq,← Aux.REPLICATE_eq] at hr
        refine mkOut (k := 0) ?_ hr (upd_agree b (fresh _))
        rw [inc0]
        show bviSem.evaluate ([.Op (.MemOp .RefArray) c],E,t0) =
          (Rval [adj _ (.RefPtr True (LEAST (fun p => ¬ FDOM s.refs p)))],_)
        rw [H.eqs.ref,upd_self]
        refine op_run ev ?_
        rw [List.map_cons,List.map_cons,List.map_nil,H.eqs.num]
        refine bvi_app (r := {bviSem.bvi_to_bvl t with refs := FUPDATE t.refs (LEAST (fun p => ¬ FDOM t.refs p),
          .ValueArray (REPLICATE (Num i) (adj b x)))}) (by intro h; cases h) rfl ?_
        show (if 0 ≤ i then _ else _) = _
        rw [if_pos hi]
        rfl
      · cases hd'
    | _ :: _ :: _, _, hd => cases hd
  | _ => cases hd

theorem val_refByte (H : Given κ φ adj ok) (fl : Prop) : Val κ φ adj ok (.MemOp (.RefByte fl)) := by
  intro c vs E t0 t s b hs hk hv hg hl ev q s2 hd
  simp only [bvlSem.do_app] at hd
  split at hd
  all_goals try (first | contradiction | (cases hd; done) | (rename_i h _; cases h; done) | (rename_i h; cases h; done))
  rename_i im i w hop hvs
  cases hop
  split at hd
  · cases hd
  rename_i hfl
  split at hd
  · rename_i hi
    cases hd
    have hvs' := rev_two hvs
    subst hvs'
    refine mkOut (k := 0) ?_ (H.addBytes b s t _ _ False (REPLICATE (Num i) (i2w w)) hs hk (fresh s.refs) (fresh t.refs))
      (upd_agree b (fresh s.refs))
    rw [inc0]
    show bviSem.evaluate ([.Op (.MemOp (.RefByte fl)) c],E,t0) =
      (Rval [adj _ (.RefPtr True (LEAST (fun p => ¬ FDOM s.refs p)))],_)
    rw [H.eqs.ref]
    erw [upd_self]
    refine op_run ev ?_
    simp only [List.map_cons,List.map_nil,H.eqs.num,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.cons_append]
    simp only [bviSem.do_app,bviSem.do_app_aux,reduceCtorEq,if_false]
    rw [if_pos (show 0 ≤ i ∧ ∃ w1 : word8, w = Int.ofNat (w2n w1) from hi)]
    dsimp only
    obtain ⟨m,rfl⟩ : ∃ m : Nat, i = m := ⟨i.toNat,by omega⟩
    rw [num_nat,Aux.REPLICATE_eq,show fl = False from propext ⟨hfl,False.elim⟩]
    rfl
  · cases hd

theorem ref_bytes {b : Nat → Nat} {s : bvlSem.state (Nat × κ) φ} {t : bviSem.state κ φ} (hs : SR adj b s t)
    {p fl ws} (h : FLOOKUP s.refs p = some (.ByteArray fl ws)) :
    FLOOKUP t.refs (b p) = some (.ByteArray fl ws) := by
  have := hs.refs p
  rw [h] at this
  exact this

theorem val_copyByte (H : Given κ φ adj ok) (fl : Prop) : Val κ φ adj ok (.MemOp (.CopyByte fl)) := by
  intro c vs E t0 t s b hs hk hv hg hl ev q s2 hd
  simp only [bvlSem.do_app] at hd
  split at hd
  all_goals try (first | contradiction | (cases hd; done) | (rename_i h _; cases h; done) | (rename_i h; cases h; done))
  · -- copying into an existing array
    rename_i fr l1 src so len l2 dst dof hop hvs
    cases hop
    split at hd
    · cases hd
    rename_i hfl
    split at hd
    · rename_i f1 ws f ds h1 h2
      split at hd
      · rename_i ds' hc
        cases hd
        refine mkOut (k := 0) ?_ (H.updBytes b s t dst f ds' hs (look_dom h2)) (fun _ _ => rfl)
        rw [inc0]
        show bviSem.evaluate ([.Op (.MemOp (.CopyByte fl)) c],E,t0) = (Rval [adj b bvlSem.Unit],_)
        rw [H.eqs.unit]
        refine op_run ev ?_
        rw [← List.map_reverse,hvs]
        simp only [List.map_cons,List.map_nil,H.eqs.num,H.eqs.ref]
        simp only [bviSem.do_app,bviSem.do_app_aux,reduceCtorEq,if_false,bvlSem.do_app]
        rw [if_neg hfl,show (bviSem.bvi_to_bvl t).refs = t.refs from rfl,ref_bytes hs h1,ref_bytes hs h2]
        dsimp only
        rw [hc]
        rfl
      · cases hd
    · cases hd
  · -- copying into a fresh array
    rename_i fr l1 src so len hop hvs
    cases hop
    split at hd
    · rename_i hfl
      split at hd
      · rename_i f1 ws h1
        split at hd
        · rename_i ds hc
          cases hd
          refine mkOut (k := 0) ?_ (H.addBytes b s t _ _ True ds hs hk (fresh s.refs) (fresh t.refs))
            (upd_agree b (fresh s.refs))
          rw [inc0]
          show bviSem.evaluate ([.Op (.MemOp (.CopyByte fl)) c],E,t0) =
            (Rval [adj _ (.RefPtr True (LEAST (fun p => ¬ FDOM s.refs p)))],_)
          rw [H.eqs.ref]
          erw [upd_self]
          refine op_run ev ?_
          rw [← List.map_reverse,hvs]
          simp only [List.map_cons,List.map_nil,H.eqs.num,H.eqs.ref]
          simp only [bviSem.do_app,bviSem.do_app_aux,reduceCtorEq,if_false,bvlSem.do_app]
          rw [if_pos hfl,show (bviSem.bvi_to_bvl t).refs = t.refs from rfl,ref_bytes hs h1]
          dsimp only
          rw [hc]
          rfl
        · cases hd
      · cases hd
    · cases hd

theorem val_xorByte (H : Given κ φ adj ok) : Val κ φ adj ok (.MemOp .XorByte) := by
  intro c vs E t0 t s b hs hk hv hg hl ev q s2 hd
  simp only [bvlSem.do_app] at hd
  split at hd
  all_goals try (first | contradiction | (cases hd; done) | (rename_i h _; cases h; done) | (rename_i h; cases h; done))
  rename_i l1 dst l2 src hop hvs
  split at hd
  · rename_i f1 ws f ds h1 h2
    split at hd
    · rename_i ds' hc
      cases hd
      refine mkOut (k := 0) ?_ (H.updBytes b s t dst f ds' hs (look_dom h2)) (fun _ _ => rfl)
      rw [inc0]
      show bviSem.evaluate ([.Op (.MemOp .XorByte) c],E,t0) = (Rval [adj b bvlSem.Unit],_)
      rw [H.eqs.unit]
      refine op_run ev ?_
      rw [← List.map_reverse,hvs]
      simp only [List.map_cons,List.map_nil,H.eqs.ref]
      simp only [bviSem.do_app,bviSem.do_app_aux,reduceCtorEq,if_false,bvlSem.do_app]
      rw [show (bviSem.bvi_to_bvl t).refs = t.refs from rfl,ref_bytes hs h1,ref_bytes hs h2]
      dsimp only
      rw [hc]
      rfl
    · cases hd
  · cases hd

theorem not_thunk (F : Eqs adj ok) {b : Nat → Nat} {s : bvlSem.state (Nat × κ) φ} {t : bviSem.state κ φ}
    (hs : SR adj b s t) {x : V} (h : bvlSem.dest_thunk x s.refs = .NotThunk) :
    bvlSem.dest_thunk (adj b x) t.refs = .NotThunk := by
  cases x with
  | RefPtr l p =>
    rw [F.ref]
    unfold bvlSem.dest_thunk at h ⊢
    have hr := hs.refs p
    dsimp only at h ⊢
    cases e : FLOOKUP s.refs p with
    | none => rw [e] at h; cases h
    | some v =>
      rw [e] at h hr
      cases v with
      | Thunk m v => dsimp only at h; split at h <;> cases h
      | _ => dsimp only at hr; rw [hr]
  | Number i => rw [F.num]; rfl
  | Word64 i => rw [F.w64]; rfl
  | CodePtr i => rw [F.code]; rfl
  | Block tg vs => rw [F.block]; rfl

theorem bad_thunk (F : Eqs adj ok) {b : Nat → Nat} {s : bvlSem.state (Nat × κ) φ} {t : bviSem.state κ φ}
    (hs : SR adj b s t) {m} {x : V} (h : ¬ bvlSem.bad_thunk_update m x s.refs) :
    ¬ bvlSem.bad_thunk_update m (adj b x) t.refs := by
  rintro ⟨rfl,h2⟩
  apply h
  refine ⟨rfl,fun e => h2 (not_thunk F hs e)⟩

theorem val_thunk (H : Given κ φ adj ok) (th) : Val κ φ adj ok (.ThunkOp th) := by
  intro c vs E t0 t s b hs hk hv hg hl ev q s2 hd
  simp only [bvlSem.do_app] at hd
  split at hd
  · -- allocation
    rename_i m x hvs
    split at hd
    · cases hd
    rename_i hbad
    cases hd
    have hvs' := rev_one hvs
    subst hvs'
    have hkx : ok s.refs x := hv x (by simp)
    have hr := H.addThunk b s t _ _ m x hs hk (fresh s.refs) (fresh t.refs)
    rw [← H.eqs.adj_eq (upd_agree b (fresh s.refs)) hkx] at hr
    refine mkOut (k := 0) ?_ hr (upd_agree b (fresh _))
    rw [inc0]
    show bviSem.evaluate ([.Op (.ThunkOp (.AllocThunk m)) c],E,t0) =
      (Rval [adj _ (.RefPtr False (LEAST (fun p => ¬ FDOM s.refs p)))],_)
    rw [H.eqs.ref,upd_self]
    refine op_run ev ?_
    simp only [List.map_cons,List.map_nil,List.reverse_cons,List.reverse_nil,List.nil_append]
    simp only [bviSem.do_app,bviSem.do_app_aux,reduceCtorEq,if_false,bvlSem.do_app]
    rw [show (bviSem.bvi_to_bvl t).refs = t.refs from rfl,if_neg (bad_thunk H.eqs hs hbad)]
    rfl
  · rename_i m l p x hvs
    split at hd
    · cases hd
    rename_i hfl
    split at hd
    · cases hd
    rename_i hbad
    split at hd
    · rename_i v0 h1
      cases hd
      refine mkOut (k := 0) ?_ (H.updThunk b s t p m x hs hk (look_dom h1)) (fun _ _ => rfl)
      rw [inc0]
      show bviSem.evaluate ([.Op (.ThunkOp (.UpdateThunk m)) c],E,t0) = (Rval [adj b bvlSem.Unit],_)
      rw [H.eqs.unit]
      refine op_run ev ?_
      rw [← List.map_reverse,hvs]
      have h2 : FLOOKUP t.refs (b p) = some (.Thunk .NotEvaluated (adj b v0)) := by
        have := hs.refs p
        rw [h1] at this
        exact this
      simp only [List.map_cons,List.map_nil,H.eqs.ref]
      simp only [bviSem.do_app,bviSem.do_app_aux,reduceCtorEq,if_false,bvlSem.do_app]
      rw [if_neg hfl,show (bviSem.bvi_to_bvl t).refs = t.refs from rfl,if_neg (bad_thunk H.eqs hs hbad),h2]
      rfl
    · cases hd
  · cases hd

/-! ### constants built at run time -/

theorem part_sim (H : Given κ φ adj ok) (p) (m : Nat → V) {b : Nat → Nat} {s : bvlSem.state (Nat × κ) φ}
    {t : bviSem.state κ φ} (hs : SR adj b s t) (hk : SOK ok s) :
    ∃ b1 rt, bvlSem.do_part (fun k => adj b (m k)) p t.refs = (adj b1 (bvlSem.do_part m p s.refs).1,rt) ∧
      SR adj b1 {s with refs := (bvlSem.do_part m p s.refs).2} {t with refs := rt} ∧
      (∀ a, FDOM s.refs a → b a = b1 a) ∧ (∀ a, FDOM s.refs a → FDOM (bvlSem.do_part m p s.refs).2 a) := by
  cases p with
  | Int i => exact ⟨b,t.refs,by simp only [bvlSem.do_part]; rw [H.eqs.num],hs,fun _ _ => rfl,fun _ h => h⟩
  | W64 i => exact ⟨b,t.refs,by simp only [bvlSem.do_part]; rw [H.eqs.w64],hs,fun _ _ => rfl,fun _ h => h⟩
  | Con tg ns =>
    refine ⟨b,t.refs,?_,hs,fun _ _ => rfl,fun _ h => h⟩
    simp only [bvlSem.do_part]
    rw [H.eqs.block,List.map_map]
    rfl
  | Str str =>
    refine ⟨UPDATE (LEAST (fun p => ¬ FDOM s.refs p)) (LEAST (fun p => ¬ FDOM t.refs p)) b,
      FUPDATE t.refs (LEAST (fun p => ¬ FDOM t.refs p),.ByteArray True ((mlstring.explode str).map (n2w ∘ ORD))),
      ?_,H.addBytes b s t _ _ True _ hs hk (fresh _) (fresh _),upd_agree b (fresh _),
      fun a ha => (dom_upd _ _ _ _).2 (Or.inr ha)⟩
    show _ = (adj _ (.RefPtr True (LEAST (fun p => ¬ FDOM s.refs p))),_)
    rw [H.eqs.ref,upd_self]
    rfl

theorem build_step (m : Nat → V) (n : Nat) (p) (ps) (rs : Refs) :
    bvlSem.do_build m n (p::ps) rs =
      bvlSem.do_build (UPDATE n (bvlSem.do_part m p rs).1 m) (n+1) ps (bvlSem.do_part m p rs).2 := rfl

theorem part_ok (H : Given κ φ adj ok) (p) (m : Nat → V) (n : Nat) {s : bvlSem.state (Nat × κ) φ}
    (hk : SOK ok s) (hm : ∀ k, ok s.refs (m k)) :
    SOK ok {s with refs := (bvlSem.do_part m p s.refs).2} ∧
      ∀ k, ok (bvlSem.do_part m p s.refs).2 (UPDATE n (bvlSem.do_part m p s.refs).1 m k) := by
  have key := fun k => H.buildOk [p,.Con 0 [k]] m n s
    (.Block 0 [UPDATE n (bvlSem.do_part m p s.refs).1 m k]) (bvlSem.do_part m p s.refs).2
    ⟨by
      rw [build_step,build_step]
      simp only [bvlSem.do_part,bvlSem.do_build]
      rw [show n+1+1-1 = n+1 from rfl]
      simp only [UPDATE,if_true]
      rfl,hk,hm⟩
  exact ⟨(key 0).1,fun k => (H.eqs.okblock _ _ _).1 (key k).2 _ (by simp)⟩

theorem build_sim (H : Given κ φ adj ok) : ∀ ps (m : Nat → V) (n : Nat) (b : Nat → Nat)
    (s : bvlSem.state (Nat × κ) φ) (t : bviSem.state κ φ), SR adj b s t → SOK ok s → (∀ k, ok s.refs (m k)) →
    ∃ b1 rt, bvlSem.do_build (fun k => adj b (m k)) n ps t.refs = (adj b1 (bvlSem.do_build m n ps s.refs).1,rt) ∧
      SR adj b1 {s with refs := (bvlSem.do_build m n ps s.refs).2} {t with refs := rt} ∧
      (∀ a, FDOM s.refs a → b a = b1 a) := by
  intro ps
  induction ps with
  | nil => intro m n b s t hs hk hm; exact ⟨b,t.refs,rfl,hs,fun _ _ => rfl⟩
  | cons p ps ih =>
    intro m n b s t hs hk hm
    obtain ⟨b1,rt,e1,r1,a1,d1⟩ := part_sim H p m hs hk
    obtain ⟨k1,k2⟩ := part_ok H p m n hk hm
    obtain ⟨b2,rt2,e2,r2,a2⟩ := ih (UPDATE n (bvlSem.do_part m p s.refs).1 m) (n+1) b1 _ _ r1 k1 k2
    refine ⟨b2,rt2,?_,r2,fun a ha => (a1 a ha).trans (a2 a (d1 a ha))⟩
    rw [build_step,e1]
    rw [build_step,← e2]
    dsimp only
    congr 1
    funext k
    unfold UPDATE
    by_cases hkn : n = k
    · rw [if_pos hkn,if_pos hkn]
    · rw [if_neg hkn,if_neg hkn]
      exact H.eqs.adj_eq a1 (hm k)

theorem val_build (H : Given κ φ adj ok) (ps) : Val κ φ adj ok (.BlockOp (.Build ps)) := by
  intro c vs E t0 t s b hs hk hv hg hl ev q s2 hd
  cases hvs : vs.reverse with
  | cons a l => rw [hvs] at hd; cases hd
  | nil =>
  rw [hvs] at hd
  have hd' : (Rval ((bvlSem.do_build_const ps s.refs).1,{s with refs := (bvlSem.do_build_const ps s.refs).2}) :
    semanticPrimitives.result (V × bvlSem.state (Nat × κ) φ) V) = Rval (q,s2) := hd
  cases hd'
  obtain ⟨b1,rt,e1,r1,a1⟩ := build_sim H ps (fun _ => .Number 0) 0 b s t hs hk (fun _ => H.eqs.oknum _ _)
  refine mkOut (k := 0) ?_ r1 a1
  rw [inc0]
  show bviSem.evaluate ([.Op (.BlockOp (.Build ps)) c],E,t0) = _
  refine op_run ev ?_
  rw [← List.map_reverse,hvs]
  refine bvi_app (r := {bviSem.bvi_to_bvl t with refs := rt}) (by intro h; cases h) rfl ?_
  show Rval ((bvlSem.do_build_const ps t.refs).1,
    {bviSem.bvi_to_bvl t with refs := (bvlSem.do_build_const ps t.refs).2}) = _
  have e : bvlSem.do_build_const ps t.refs = (adj b1 (bvlSem.do_build_const ps s.refs).1,rt) := by
    rw [show (fun k : Nat => adj b (.Number 0)) = (fun _ => bvlSem.v.Number 0) from funext fun _ => H.eqs.num _ _] at e1
    exact e1
  rw [e]

/-! ### operations of BVI only -/

theorem val_mutCons (tg i) : Val κ φ adj ok (.MemOp (.MutCons tg i)) := by
  intro c vs E t0 t s b hs hk hv hg hl ev q s2 hd
  simp only [bvlSem.do_app] at hd
  cases hd

theorem val_updateCons : Val κ φ adj ok (.MemOp .UpdateCons) := by
  intro c vs E t0 t s b hs hk hv hg hl ev q s2 hd
  simp only [bvlSem.do_app] at hd
  cases hd

theorem val_finaliseCons : Val κ φ adj ok (.MemOp .FinaliseCons) := by
  intro c vs E t0 t s b hs hk hv hg hl ev q s2 hd
  simp only [bvlSem.do_app] at hd
  cases hd

end Aux.M11PartF
