import CakeML.Aux.M11PartF.Core

/-! Simulation of the primitive operations, part 1: tools, plain and global-variable operations. -/
open Classical
noncomputable section
namespace Aux.M11PartF
open HOL bvl_to_bvi backend_common
open semanticPrimitives (Rval Rerr Rraise Rabort Rtype_error Rtimeout_error Rffi_error)
set_option maxRecDepth 4096

/-- the operations that are compiled to themselves and need no special treatment -/
def Plain (op : closLang.op) : Prop :=
  (∀ i, op ≠ .IntOp (.Const i)) ∧ op ≠ .MemOp .Ref ∧
  (∀ flag, op ≠ .MemOp (.RefByte flag)) ∧ op ≠ .MemOp .RefArray ∧
  (∀ n, op ≠ .GlobOp (.Global n)) ∧ (∀ n, op ≠ .GlobOp (.SetGlobal n)) ∧ op ≠ .GlobOp .AllocGlobal ∧
  op ≠ .Install ∧ (∀ t, op ≠ .ThunkOp t) ∧
  (∀ n, op ≠ .BlockOp (.FromList n)) ∧ op ≠ .MemOp .FromListByte ∧ op ≠ .MemOp .ToListByte ∧
  (∀ c, op ≠ .BlockOp (.Build c)) ∧ op ≠ .MemOp .XorByte ∧
  (∀ b, op ≠ .MemOp (.CopyByte b)) ∧ op ≠ .MemOp .ConcatByteVec ∧ (∀ n, op ≠ .Label n)

/-- facts about the state relation, stated in `BvlToBviProof` for the actual value translation -/
structure Given (κ φ : Type) (adj : Adj) (ok : OK) : Prop where
  eqs : Eqs adj ok
  app : ∀ b (s : bvlSem.state (Nat × κ) φ) (t : bviSem.state κ φ) op a q r, SR adj b s t → Plain op →
    bvlSem.do_app op (List.reverse a) s = Rval (q,r) → (∀ v ∈ a.reverse, ok s.refs v) →
    ∃ t3, bviSem.do_app op (a.reverse.map (adj b)) t = Rval (adj b q,t3) ∧ SR adj b r t3
  addBytes : ∀ b (s : bvlSem.state (Nat × κ) φ) (t : bviSem.state κ φ) pp qq fl ws,
    SR adj b s t → SOK ok s → ¬ FDOM s.refs pp → ¬ FDOM t.refs qq →
    SR adj (UPDATE pp qq b) {s with refs := FUPDATE s.refs (pp,.ByteArray fl ws)}
      {t with refs := FUPDATE t.refs (qq,.ByteArray fl ws)}
  addThunk : ∀ b (s : bvlSem.state (Nat × κ) φ) (t : bviSem.state κ φ) pp qq m v,
    SR adj b s t → SOK ok s → ¬ FDOM s.refs pp → ¬ FDOM t.refs qq →
    SR adj (UPDATE pp qq b) {s with refs := FUPDATE s.refs (pp,.Thunk m v)}
      {t with refs := FUPDATE t.refs (qq,.Thunk m (adj (UPDATE pp qq b) v))}
  updBytes : ∀ b (s : bvlSem.state (Nat × κ) φ) (t : bviSem.state κ φ) p fl ws,
    SR adj b s t → FDOM s.refs p →
    SR adj b {s with refs := FUPDATE s.refs (p,.ByteArray fl ws)}
      {t with refs := FUPDATE t.refs (b p,.ByteArray fl ws)}
  updVals : ∀ b (s : bvlSem.state (Nat × κ) φ) (t : bviSem.state κ φ) p vs,
    SR adj b s t → FDOM s.refs p →
    SR adj b {s with refs := FUPDATE s.refs (p,.ValueArray vs)}
      {t with refs := FUPDATE t.refs (b p,.ValueArray (vs.map (adj b)))}
  updThunk : ∀ b (s : bvlSem.state (Nat × κ) φ) (t : bviSem.state κ φ) p m v,
    SR adj b s t → SOK ok s → FDOM s.refs p →
    SR adj b {s with refs := FUPDATE s.refs (p,.Thunk m v)}
      {t with refs := FUPDATE t.refs (b p,.Thunk m (adj b v))}
  const : ∀ i env (s : bviSem.state κ φ), bviSem.evaluate ([compile_int i],env,s) = (Rval [.Number i],s)
  smallAdd : ∀ m k len : Nat, m + k ≤ len →
    backendProps.bounded_smallnum_app (some len) .SmallAdd (Int.ofNat m) (Int.ofNat k) =
      some (.inl (Int.ofNat (m+k)))
  allocCode : ∀ (s : bviSem.state κ φ) p n ls k,
    FLOOKUP s.refs p = some (.ValueArray (.Number (Int.ofNat (n+1)) :: ls)) ∧
    n ≤ ls.length ∧ s.global = some p →
    ∃ p1 c extra, (p1 ≠ p → ¬ FDOM s.refs p1) ∧ n+k+1 ≤ ls.length + extra ∧
    bviSem.evaluate ([AllocGlobal_code.2],[.Number (Int.ofNat k)],bviProps.inc_clock c s) =
      (Rval [bvlSem.Unit],
        {s with global := some p1
                refs := FUPDATE (FUPDATE s.refs (p,.ValueArray (.Number (Int.ofNat (n+k+1)) :: ls)))
                  (p1,.ValueArray (.Number (Int.ofNat (n+k+1)) :: ls ++ List.replicate extra (.Number 0)))})
  listLen : ∀ (s : bviSem.state κ φ) lv vs,
    (∃ md, sptree.lookup ListLength_location s.code = some (3,ListLength_code.2,md)) ∧
    bvlSem.v_to_list lv = some vs →
    ∃ c, bviSem.evaluate ([ListLength_code.2],[lv,.Number 0,lv],bviProps.inc_clock c s) =
      (Rval [.Number (Int.ofNat vs.length)],s)
  fromList : ∀ p fl b lv vs n bs (s : bviSem.state κ φ),
    bvlSem.v_to_list lv = some (vs.map (fun n => bvlSem.v.Number (Int.ofNat n))) ∧ vs.length ≤ bs.length ∧
    (∃ md, sptree.lookup FromListByte_location s.code = some (3,FromListByte_code.2,md)) ∧
    EVERY (fun n => n < 256) vs ∧ FLOOKUP s.refs p = some (.ByteArray fl bs) ∧ n = bs.length - vs.length →
    ∃ c, bviSem.evaluate ([FromListByte_code.2],[lv,.Number (Int.ofNat n),.RefPtr b p],bviProps.inc_clock c s) =
      (Rval [.RefPtr b p], {s with refs := FUPDATE s.refs (p,.ByteArray fl (bs.take n ++ vs.map (fun n => (n2w n : word8))))})
  toList : ∀ fl b bs rest p (s : bviSem.state κ φ),
    (∃ md, sptree.lookup ToListByte_location s.code = some (3,ToListByte_code.2,md)) ∧
    FLOOKUP s.refs p = some (.ByteArray fl (bs ++ rest)) →
    ∃ c, bviSem.evaluate ([ToListByte_code.2],
      [bvlSem.list_to_v (rest.map (fun b => .Number (Int.ofNat (w2n b)))),
       .Number (Int.ofNat bs.length),.RefPtr b p],bviProps.inc_clock c s) =
      (Rval [bvlSem.list_to_v (bs.map (fun b => .Number (Int.ofNat (w2n b))) ++
                              rest.map (fun b => .Number (Int.ofNat (w2n b))))],
       {s with refs := FUPDATE s.refs (p,.ByteArray fl (bs ++ rest))})
  sumList : ∀ (s : bviSem.state κ φ) lv (ps : List Nat) (wss : List (List word8)) n,
    (∃ md, sptree.lookup SumListLength_location s.code = some (2,SumListLength_code.2,md)) ∧
    bvlSem.v_to_list lv = some (ps.map (bvlSem.v.RefPtr True)) ∧
    ps.map (FLOOKUP s.refs) = wss.map (fun ws => some (bvlSem.ref.ByteArray True ws)) →
    ∃ c, bviSem.evaluate ([SumListLength_code.2],[lv,.Number (Int.ofNat n)],bviProps.inc_clock c s) =
      (Rval [.Number (Int.ofNat (n+wss.flatten.length))],s)
  concat : ∀ dst b lv (ps : List Nat) (wss : List (List word8)) (s : bviSem.state κ φ) ds1 ds2 n,
    (∃ md, sptree.lookup SumListLength_location s.code = some (2,SumListLength_code.2,md)) ∧
    (∃ md, sptree.lookup ConcatByte_location s.code = some (3,ConcatByte_code.2,md)) ∧
    bvlSem.v_to_list lv = some (ps.map (bvlSem.v.RefPtr True)) ∧ ¬ dst ∈ ps ∧
    ps.map (FLOOKUP s.refs) = wss.map (fun ws => some (bvlSem.ref.ByteArray True ws)) ∧
    FLOOKUP s.refs dst = some (.ByteArray True (ds1++ds2)) ∧ n = ds1.length ∧
    wss.flatten.length = ds2.length →
    ∃ c, bviSem.evaluate ([ConcatByte_code.2],[lv,.Number (Int.ofNat n),.RefPtr b dst],bviProps.inc_clock c s) =
      (Rval [.RefPtr b dst], {s with refs := FUPDATE s.refs (dst,.ByteArray True (ds1++wss.flatten))})
  vtl : ∀ b x, bvlSem.v_to_list (adj b x) = Option.map (List.map (adj b)) (bvlSem.v_to_list x)
  ltv : ∀ (xs : List V) b, bvlSem.list_to_v (xs.map (adj b)) = adj b (bvlSem.list_to_v xs)
  mlstr : ∀ b (s : bvlSem.state (Nat × κ) φ) (t : bviSem.state κ φ) v str, SR adj b s t →
    bvlSem.v_to_mlstring s.refs v = some str → bvlSem.v_to_mlstring t.refs (adj b v) = some str
  words : ∀ b v ns, bvlSem.v_to_list v = some (ns.map bvlSem.v.Word64) → bvlSem.v_to_words (adj b v) = some ns
  buildOk : ∀ parts m n (r : bvlSem.state (Nat × κ) φ) q rs,
    bvlSem.do_build m n parts r.refs = (q,rs) ∧ SOK ok r ∧ (∀ k, ok r.refs (m k)) →
    SOK ok {r with refs := rs} ∧ ok rs q

section
variable {κ φ : Type} {adj : Adj} {ok : OK}

/-- the simulation of the successful runs of one operation -/
def Val (κ φ : Type) (adj : Adj) (ok : OK) (op : closLang.op) : Prop :=
  ∀ (c : List bvi.exp) (vs : List V) (E : List V) (t0 t : bviSem.state κ φ)
    (s : bvlSem.state (Nat × κ) φ) b,
    SR adj b s t → SOK ok s → (∀ v ∈ vs, ok s.refs v) → IS_SOME t.global → c.length = vs.length →
    bviSem.evaluate (c,E,t0) = (Rval (vs.map (adj b)),t) →
    ∀ q s2, bvlSem.do_app op vs.reverse s = Rval (q,s2) →
      Out adj s.refs b [compile_op op c] E t0 (Rval [q]) s2

theorem fresh {β : Type} (f : fmap Nat β) : ¬ FDOM f (LEAST (fun p => ¬ FDOM f p)) := by
  have h : ∃ p, ¬ FDOM f p := by
    obtain ⟨l,hl⟩ := f.finite
    have hb : ∀ (l : List Nat), ∃ n, ∀ x ∈ l, x < n := by
      intro l
      induction l with
      | nil => exact ⟨0,by simp⟩
      | cons a l ih =>
        obtain ⟨n,hn⟩ := ih
        refine ⟨max (a+1) n,?_⟩
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · omega
        · have := hn x hx; omega
    obtain ⟨n,hn⟩ := hb l
    refine ⟨n,fun h => ?_⟩
    have h' : (f.look n).isSome := h
    have : n ∈ l := hl n h'
    exact absurd (hn n this) (Nat.lt_irrefl _)
  exact (Aux.LEAST_spec _ h).1

theorem look_dom {β : Type} {f : fmap Nat β} {p : Nat} {v : β} (h : FLOOKUP f p = some v) : FDOM f p := by
  have h' : f.look p = some v := h
  show (f.look p).isSome
  rw [h']; rfl

theorem dom_look {β : Type} {f : fmap Nat β} {p : Nat} (h : FDOM f p) : ∃ v, FLOOKUP f p = some v :=
  (Aux.FDOM_iff f p).1 h

theorem look_upd {β : Type} (f : fmap Nat β) (p k : Nat) (v : β) :
    FLOOKUP (FUPDATE f (p,v)) k = if k = p then some v else FLOOKUP f k := by
  by_cases h : k = p <;> simp [FLOOKUP,FUPDATE,h]

theorem dom_upd {β : Type} (f : fmap Nat β) (p k : Nat) (v : β) :
    FDOM (FUPDATE f (p,v)) k ↔ k = p ∨ FDOM f k := by
  by_cases h : k = p <;> simp [FDOM,FUPDATE,h]

theorem fupd_id {β : Type} {f : fmap Nat β} {p : Nat} {v : β} (h : FLOOKUP f p = some v) :
    FUPDATE f (p,v) = f := by
  have h' : f.look p = some v := h
  cases f with
  | mk look fin =>
    unfold FUPDATE
    congr 1
    funext x
    by_cases hx : x = p
    · subst hx; simp only [if_true]; exact h'.symm
    · simp [hx]

/-- evaluation of an operation whose arguments are already evaluated -/
theorem op_run {op : closLang.op} {c : List bvi.exp} {E : List V} {t0 t t2 : bviSem.state κ φ} {us : List V} {q : V}
    (h : bviSem.evaluate (c,E,t0) = (Rval us,t)) (hd : bviSem.do_app op us.reverse t = Rval (q,t2)) :
    bviSem.evaluate ([.Op op c],E,t0) = (Rval [q],t2) := by
  rw [ev_op,h]; dsimp only; rw [hd]

theorem let_run {c : List bvi.exp} {x : bvi.exp} {E : List V} {t0 t : bviSem.state κ φ} {us : List V} {k : Nat} {R}
    (h : bviSem.evaluate (c,E,t0) = (Rval us,t))
    (hx : bviSem.evaluate ([x],us ++ E,bviProps.inc_clock k t) = R) :
    bviSem.evaluate ([.Let c x],E,bviProps.inc_clock k t0) = R := by
  rw [ev_let,ev_add h (by intro h; cases h)]
  exact hx

/-- a call of an installed runtime stub -/
theorem stub_call {args : List bvi.exp} {E us : List V} {t t1 t2 : bviSem.state κ φ} {k0 k L n : Nat} {x md} {r}
    (h : bviSem.evaluate (args,E,bviProps.inc_clock k0 t) = (Rval us,t1))
    (hl : sptree.lookup L t1.code = some (n,x,md)) (hn : us.length = n)
    (hx : bviSem.evaluate ([x],us,bviProps.inc_clock k t1) = (Rval r,t2)) :
    bviSem.evaluate ([.Call 0 (some L) args none],E,bviProps.inc_clock (k0+(1+k)) t) = (Rval r,t2) := by
  refine (call_aux (x := x) h ?_).trans ?_
  · simp only [bvlSem.find_code]
    rw [hl]; dsimp only; rw [if_pos hn]
  · rw [hx]

theorem small_const {i : Nat} (hi : i ≤ 10000) (s : bviSem.state κ φ) (env : List V) :
    bviSem.evaluate ([.Op (.IntOp (.Const (i : Int))) []],env,s) = (Rval [.Number i],s) :=
  ev_const _ (small_nat hi) s env

theorem ev_v0 (v : V) (E : List V) (s : bviSem.state κ φ) :
    bviSem.evaluate ([.Var 0],v::E,s) = (Rval [v],s) := by
  rw [ev_var,if_pos (by simp)]; rfl

theorem ev_v1 (v w : V) (E : List V) (s : bviSem.state κ φ) :
    bviSem.evaluate ([.Var 1],v::w::E,s) = (Rval [w],s) := by
  rw [ev_var,if_pos (by simp)]; rfl

/-- evaluation of lists, with values -/
theorem cons_run {x y : bvi.exp} {xs : List bvi.exp} {E : List V} {s s1 s2 : bviSem.state κ φ} {v : V} {vs : List V}
    (h1 : bviSem.evaluate ([x],E,s) = (Rval [v],s1)) (h2 : bviSem.evaluate (y::xs,E,s1) = (Rval vs,s2)) :
    bviSem.evaluate (x::y::xs,E,s) = (Rval (v::vs),s2) := by
  rw [ev_cons,h1]; dsimp only; rw [h2]; rfl

/-- update of the heap part of related states -/
theorem SR.heap {b b' : Nat → Nat} {s : bvlSem.state (Nat × κ) φ} {t : bviSem.state κ φ} (h : SR adj b s t)
    (rs : Refs) (gs : List (Option V)) (rt : Refs) (g : Option Nat)
    (h1 : INJ b' (FDOM rs) (FDOM rt))
    (h2 : ∀ k, match FLOOKUP rs k with
      | none => True
      | some (.ValueArray vs) => FLOOKUP rt (b' k) = some (.ValueArray (vs.map (adj b')))
      | some (.ByteArray fl bs) => FLOOKUP rt (b' k) = some (.ByteArray fl bs)
      | some (.Thunk m v) => FLOOKUP rt (b' k) = some (.Thunk m (adj b' v))
      | some (.MutBlock tg fin l c r) => FLOOKUP rt (b' k) = some (.MutBlock tg fin l c r))
    (h3 : ∀ p, g = some p → p ∉ IMAGE b' (FDOM rs) ∧
      (∃ z, FLOOKUP rt p = some (.ValueArray
        (.Number (Int.ofNat (gs.length + 1)) ::
          (gs.map (fun x => misc.the (.Number 0) (x.map (adj b'))) ++
            List.replicate (z - (gs.length + 1)) (.Number 0)))) ∧ gs.length + 1 ≤ z)) :
    SR adj b' {s with refs := rs, globals := gs} {t with refs := rt, global := g} where
  inj := h1
  refs := h2
  ffi := h.ffi
  global := h3
  clock := h.clock
  oracle := h.oracle
  compile := h.compile
  allocGlobal := h.allocGlobal
  listLength := h.listLength
  fromListByte := h.fromListByte
  toListByte := h.toListByte
  sumListLength := h.sumListLength
  concatByte := h.concatByte
  names := h.names
  ptr := h.ptr
  code := h.code

theorem nil_of_len {c : List bvi.exp} {vs : List V} (h : c.length = vs.length) (hv : vs.reverse = []) : c = [] := by
  have : vs = [] := by simpa using hv
  subst this
  exact List.length_eq_zero_iff.1 h

theorem rev_one {vs : List V} {x : V} (h : vs.reverse = [x]) : vs = [x] := by
  have := congrArg List.reverse h
  simpa using this

theorem rev_two {vs : List V} {x y : V} (h : vs.reverse = [x,y]) : vs = [y,x] := by
  have := congrArg List.reverse h
  simpa using this

/-! ### plain operations -/

theorem val_plain (H : Given κ φ adj ok) {op : closLang.op} (hp : Plain op)
    (hc : ∀ c, compile_op op c = .Op op c) : Val κ φ adj ok op := by
  intro c vs E t0 t s b hs hk hv hg hl ev q s2 hd
  obtain ⟨t3,h1,h2⟩ := H.app b s t op vs q s2 hs hp hd (by intro v hm; exact hv v (List.mem_reverse.1 hm))
  refine ⟨t3,b,0,?_,h2,fun _ _ => rfl⟩
  rw [inc0,hc]
  exact op_run ev (by rw [← List.map_reverse]; exact h1)

theorem ffi_err (F : Eqs adj ok) {c : List bvi.exp} {vs : List V} {E : List V} {t0 t : bviSem.state κ φ}
    {s : bvlSem.state (Nat × κ) φ} {b} (hs : SR adj b s t)
    (ev : bviSem.evaluate (c,E,t0) = (Rval (vs.map (adj b)),t)) {i x}
    (hd : bvlSem.do_app (.FFI i) vs.reverse s = Rerr (Rabort (Rffi_error x))) :
    Out adj s.refs b [compile_op (.FFI i) c] E t0 (Rerr (Rabort (Rffi_error x))) s := by
  refine ⟨t,b,0,?_,hs,fun _ _ => rfl⟩
  rw [inc0]
  show bviSem.evaluate ([.Op (.FFI i) c],E,t0) = _
  rw [ev_op,ev]
  dsimp only
  rw [← List.map_reverse]
  have : bviSem.do_app (.FFI i) (vs.reverse.map (adj b)) t = Rerr (Rabort (Rffi_error x)) := by
    simp only [bvlSem.do_app] at hd
    split at hd
    · rename_i f1 p f2 r hvs
      rw [hvs]
      simp only [List.map_cons,List.map_nil,F.ref]
      split at hd
      · rename_i bc conf f ws h1 h2
        have k1 := hs.refs p
        have k2 := hs.refs r
        rw [h1] at k1
        rw [h2] at k2
        dsimp only at k1 k2
        split at hd
        · cases hd
        · rename_i hbf
          simp only [bviSem.do_app,bviSem.do_app_aux,reduceCtorEq,if_false,bvlSem.do_app]
          rw [show (bviSem.bvi_to_bvl t).refs = t.refs from rfl,k1,k2]
          dsimp only
          rw [if_neg hbf,show (bviSem.bvi_to_bvl t).ffi = t.ffi from rfl,← hs.ffi]
          split at hd
          · cases hd
          · rename_i oc ho
            cases hd
            rfl
      · cases hd
    · cases hd
  rw [this]
  rfl

/-! ### constants and labels -/

theorem val_const (H : Given κ φ adj ok) (i : Int) : Val κ φ adj ok (.IntOp (.Const i)) := by
  intro c vs E t0 t s b hs hk hv hg hl ev q s2 hd
  simp only [bvlSem.do_app] at hd
  split at hd
  · rename_i res hr
    cases hd
    have hn : vs.reverse = [] := by
      cases hvs : vs.reverse with
      | nil => rfl
      | cons a l => rw [hvs] at hr; simp [bvlSem.do_int_app] at hr
    rw [hn] at hr
    simp only [bvlSem.do_int_app,Option.some.injEq] at hr
    subst hr
    have hc := nil_of_len hl hn
    subst hc
    rw [ev_nil] at ev
    obtain ⟨-,rfl⟩ := Prod.mk.inj ev
    refine ⟨t0,b,0,?_,hs,fun _ _ => rfl⟩
    rw [inc0]
    show bviSem.evaluate ([compile_int i],E,t0) = _
    rw [H.const]
    show _ = (Rval [adj b (.Number i)],t0)
    rw [H.eqs.num]
  · cases hd

theorem val_label (H : Given κ φ adj ok) (n : Nat) : Val κ φ adj ok (.Label n) := by
  intro c vs E t0 t s b hs hk hv hg hl ev q s2 hd
  simp only [bvlSem.do_app] at hd
  split at hd
  · rename_i hn
    cases hd
    obtain ⟨hn,hdom⟩ := hn
    refine ⟨t,b,0,?_,hs,fun _ _ => rfl⟩
    rw [inc0]
    show bviSem.evaluate ([.Op (.Label (nm n)) c],E,t0) = _
    refine op_run ev ?_
    rw [← List.map_reverse,hn]
    obtain ⟨⟨ar,e,md⟩,hlk⟩ := (Aux.domain_iff _ _).1 hdom
    obtain ⟨m,hm⟩ := hs.code n ar e md hlk
    have hd2 : sptree.domain t.code (nm n) := (Aux.domain_iff _ _).2 ⟨_,hm.1⟩
    simp only [bviSem.do_app,bviSem.do_app_aux,reduceCtorEq,if_false,List.map_nil]
    rw [if_pos ⟨trivial,hd2⟩]
    dsimp only
    rw [H.eqs.code]
  · cases hd

/-! ### global variables -/

theorem get_global_some {gs : List (Option V)} {n : Nat} {o} (h : closSem.get_global n gs = some o) :
    ∃ hn : n < gs.length, gs[n] = o := by
  unfold closSem.get_global at h
  split at h
  · rename_i hn
    cases h
    exact ⟨hn,(Aux.EL_eq n gs hn).symm⟩
  · cases h

theorem isSome_ex {α : Type} {o : Option α} (h : IS_SOME o) : ∃ p, o = some p := by
  cases o with
  | none => exact h.elim
  | some p => exact ⟨p,rfl⟩

theorem glob_el (F : Nat → Nat) {gs : List (Option V)} {n z : Nat} {x : V} (hn : n < gs.length) (hx : gs[n] = some x)
    {xs : List V} (hxs : xs = .Number (Int.ofNat (gs.length + 1)) ::
        (gs.map (fun x => misc.the (.Number 0) (x.map (adj F))) ++
          List.replicate (z - (gs.length + 1)) (.Number 0))) :
    n + 1 < xs.length ∧ EL (n+1) xs = adj F x := by
  have h : n + 1 < xs.length := by
    rw [hxs]; simp only [List.length_cons,List.length_append,List.length_map]; omega
  refine ⟨h,?_⟩
  rw [Aux.EL_eq _ _ h]
  subst hxs
  rw [List.getElem_cons_succ,List.getElem_append_left (by simpa using hn)]
  simp only [List.getElem_map,hx]
  rfl

theorem val_global (H : Given κ φ adj ok) (n : Nat) : Val κ φ adj ok (.GlobOp (.Global n)) := by
  intro c vs E t0 t s b hs hk hv hg hl ev q s2 hd
  obtain ⟨p,hp⟩ := isSome_ex hg
  obtain ⟨-,z,hz,hle⟩ := hs.global p hp
  simp only [bvlSem.do_app] at hd
  split at hd
  · -- a fixed global
    rename_i n' hop hvs
    cases hop
    split at hd
    · rename_i x hx
      cases hd
      obtain ⟨hn,hx⟩ := get_global_some hx
      have hc := nil_of_len hl hvs
      subst hc
      refine ⟨t,b,0,?_,hs,fun _ _ => rfl⟩
      rw [inc0]
      show bviSem.evaluate ([.Op (.GlobOp (.Global (n+1))) []],E,t0) = _
      refine op_run ev ?_
      rw [← List.map_reverse,hvs]
      obtain ⟨g1,g2⟩ := glob_el (adj := adj) b hn hx rfl
      simp only [bviSem.do_app,bviSem.do_app_aux,reduceCtorEq,if_false,List.map_nil]
      rw [hp]
      dsimp only
      rw [hz]
      dsimp only
      rw [if_pos g1,g2]
    · cases hd
  · -- an indexed global
    rename_i n' i hop hvs
    cases hop
    split at hd
    · cases hd
    rename_i hi
    split at hd
    · rename_i x hx
      cases hd
      obtain ⟨m,rfl⟩ : ∃ m : Nat, i = m := ⟨i.toNat,by omega⟩
      rw [num_nat] at hx
      obtain ⟨hn,hx⟩ := get_global_some hx
      have hn' : m + 1 < s.globals.length := hn
      have hvs' := rev_one hvs
      subst hvs'
      have hc : c.isEmpty = false := by cases c with
        | nil => simp at hl
        | cons _ _ => rfl
      refine ⟨t,b,0,?_,hs,fun _ _ => rfl⟩
      simp only [compile_op,hc,Bool.false_eq_true,if_false]
      refine let_run ev ?_
      rw [inc0,List.map_cons,List.map_nil,H.eqs.num,List.singleton_append]
      have ep : ∀ E, bviSem.evaluate ([.Op (.GlobOp .GlobalsPtr) []],E,t) = (Rval [.RefPtr True p],t) := by
        intro E
        refine op_run (ev_nil _ _) ?_
        simp only [bviSem.do_app,bviSem.do_app_aux,reduceCtorEq,if_false,List.reverse_nil,if_true]
        rw [hp]; rfl
      obtain ⟨g1,g2⟩ := glob_el (adj := adj) b hn hx rfl
      have g1' : m + 2 < (bvlSem.v.Number (Int.ofNat (s.globals.length + 1)) ::
          (s.globals.map (fun x => misc.the (.Number 0) (x.map (adj b))) ++
            List.replicate (z - (s.globals.length + 1)) (.Number 0))).length := g1
      have es : bviSem.evaluate ([.Op (.IntOp (.Smallnum .SmallAdd))
          [.Op (.GlobOp .GlobalsPtr) [],.Op (.IntOp (.Const 2)) [],.Var 0]],.Number m :: E,t) =
          (Rval [.Number (m+2 : Nat)],t) := by
        refine op_run (cons_run (ep _) (cons_run (small_const (i := 2) (by omega) _ _) (ev_v0 _ _ _))) ?_
        simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append]
        simp only [bviSem.do_app,bviSem.do_app_aux,reduceCtorEq,if_false,bvlSem.do_app]
        rw [show (bviSem.bvi_to_bvl t).refs = t.refs from rfl]
        simp only [bvlSem.smallnum_witness_length]
        rw [hz]
        dsimp only
        have := H.smallAdd m 2 (256 * LENGTH (bvlSem.v.Number (Int.ofNat (s.globals.length + 1)) ::
          (s.globals.map (fun x => misc.the (.Number 0) (x.map (adj b))) ++
            List.replicate (z - (s.globals.length + 1)) (.Number 0))))
            (by show m + 2 ≤ 256 * List.length _; omega)
        rw [show ((2:Nat):Int) = Int.ofNat 2 from rfl,show (m:Int) = Int.ofNat m from rfl,this]
        rfl
      refine op_run (cons_run es (ep _)) ?_
      simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append]
      simp only [bviSem.do_app,bviSem.do_app_aux,reduceCtorEq,if_false,bvlSem.do_app]
      rw [show (bviSem.bvi_to_bvl t).refs = t.refs from rfl,hz]
      dsimp only
      rw [if_pos ⟨by omega,by
        show ((m+2 : Nat) : Int) < ((List.length _ : Nat) : Int)
        exact Int.ofNat_lt.2 g1'⟩,num_nat]
      dsimp only
      rw [show m + 2 = m + 1 + 1 from rfl]
      have g2' := g2
      rw [show m + clos_to_bvl.num_added_globals + 1 = m + 1 + 1 from rfl] at g2'
      rw [g2']
      rfl
    · cases hd
  all_goals first | contradiction | cases hd

end
end Aux.M11PartF
