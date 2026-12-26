import CakeML.Aux.M11PartB.Compiler
import CakeML.Compiler.Backend.Semantics.BviProps

open Classical
noncomputable section
namespace Aux.M11PartB

theorem num_nat (n : Nat) : HOL.Num (Int.ofNat n) = n := by
  have h : (fun k : Nat => if 0 ≤ Int.ofNat n then Int.ofNat n = (k : Int)
      else Int.ofNat n = -(k : Int)) n := by simp
  have he := Classical.epsilon_spec
    (p := fun k : Nat => if 0 ≤ Int.ofNat n then Int.ofNat n = (k : Int)
      else Int.ofNat n = -(k : Int)) (Exists.intro n h)
  change (if 0 ≤ Int.ofNat n then Int.ofNat n = (HOL.Num (Int.ofNat n) : Int)
    else Int.ofNat n = -(HOL.Num (Int.ofNat n) : Int)) at he
  simp only [Int.ofNat_eq_natCast,Int.natCast_nonneg,if_pos,Int.natCast_inj] at he
  exact he.symm

theorem fix_clock_same {κ φ α : Type} (s : bviSem.state κ φ) (v : α) :
    bviSem.fix_clock s (v,s) = (v,s) := by
  simp [bviSem.fix_clock]

theorem evaluate_call_success {κ φ : Type} (s t : bviSem.state κ φ) env es args body name ticks vs vals
    (ha : bviSem.evaluate (es,env,s) = (.Rval vs,s))
    (hf : bvlSem.find_code (some name) vs s.code = some (args,body))
    (hc : ¬s.clock < ticks+1)
    (he : bviSem.evaluate ([body],args,bviSem.dec_clock (ticks+1) s) = (.Rval vals,t))
    (ht : t.clock ≤ (bviSem.dec_clock (ticks+1) s).clock) :
    bviSem.evaluate ([.Call ticks (some name) es none],env,s) = (.Rval vals,t) := by
  rw [bviSem.evaluate.eq_11]
  rw [if_neg (by simp),ha,fix_clock_same]
  dsimp only
  rw [hf]
  dsimp only
  rw [dif_neg hc,he]
  simp only [bviSem.fix_clock,Nat.min_eq_right ht]

theorem list_to_v_to_list (xs : List bvlSem.v) :
    bvlSem.v_to_list (bvlSem.list_to_v xs) = some xs := by
  induction xs <;> simp_all [bvlSem.v_to_list,bvlSem.list_to_v]

theorem v_to_list_to_v : ∀ v xs,
    bvlSem.v_to_list v = some xs → v = bvlSem.list_to_v xs := by
  intro v
  induction v using bvlSem.v_to_list.induct
  all_goals intro xs h
  all_goals simp_all [bvlSem.v_to_list,bvlSem.list_to_v]
  all_goals first
    | (cases h; rfl)
    | (split at h <;> simp_all [bvlSem.list_to_v])

theorem evaluate_op_same {κ φ : Type} (s : bviSem.state κ φ) env op args vs v
    (ha : bviSem.evaluate (args,env,s) = (.Rval vs,s))
    (hb : bviSem.do_app op vs.reverse s = .Rval (v,s)) :
    bviSem.evaluate ([.Op op args],env,s) = (.Rval [v],s) := by
  rw [bviSem.evaluate.eq_8,ha]
  simp only [bviSem.fix_clock,Nat.min_self,hb]

theorem evaluate_cons_same {κ φ : Type} (s : bviSem.state κ φ) env x xs v vs
    (ha : bviSem.evaluate ([x],env,s) = (.Rval [v],s))
    (hb : bviSem.evaluate (xs,env,s) = (.Rval vs,s)) :
    bviSem.evaluate (x::xs,env,s) = (.Rval (v::vs),s) := by
  cases xs with
  | nil =>
    rw [bviSem.evaluate.eq_1] at hb
    cases hb
    exact ha
  | cons y ys =>
    rw [bviSem.evaluate.eq_2,ha]
    simp only [bviSem.fix_clock,Nat.min_self,HOL.HD,hb]

theorem evaluate_if_true {κ φ : Type} (s : bviSem.state κ φ) env x y z
    (ha : bviSem.evaluate ([x],env,s) = (.Rval [bvlSem.Boolv True],s)) :
    bviSem.evaluate ([.If x y z],env,s) = bviSem.evaluate ([y],env,s) := by
  rw [bviSem.evaluate.eq_4,ha]
  simp only [bviSem.fix_clock,Nat.min_self,HOL.HD,ite_true]

theorem evaluate_if_false {κ φ : Type} (s : bviSem.state κ φ) env x y z
    (ha : bviSem.evaluate ([x],env,s) = (.Rval [bvlSem.Boolv False],s)) :
    bviSem.evaluate ([.If x y z],env,s) = bviSem.evaluate ([z],env,s) := by
  rw [bviSem.evaluate.eq_4,ha]
  simp [bviSem.fix_clock,bvlSem.Boolv,backend_common.bool_to_tag,
    backend_common.true_tag,backend_common.false_tag,HOL.HD]

theorem evaluate_tag {κ φ : Type} (s : bviSem.state κ φ) (env : List bvlSem.v) n t xs
    (hn : n < env.length) (hv : HOL.EL n env = .Block t xs) tag len :
    bviSem.evaluate ([.Op (.BlockOp (.TagLenEq tag len)) [.Var n]],env,s) =
      (.Rval [bvlSem.Boolv (t = tag ∧ xs.length = len)],s) := by
  apply evaluate_op_same s env _ _ [.Block t xs]
  · simp only [bviSem.evaluate.eq_3,hn,if_pos,hv]
  · simp [bviSem.do_app,bviSem.do_app_aux,bvlSem.do_app,
      bviSem.bvl_to_bvi,bviSem.bvi_to_bvl]

theorem evaluate_const_one {κ φ : Type} (s : bviSem.state κ φ) env :
    bviSem.evaluate ([.Op (.IntOp (.Const 1)) []],env,s) = (.Rval [.Number 1],s) := by
  apply evaluate_op_same s env _ _ []
  · exact bviSem.evaluate.eq_1 _ _
  · simp [bviSem.do_app,bviSem.do_app_aux,backend_common.small_enough_int]

theorem evaluate_tail {κ φ : Type} (s : bviSem.state κ φ) env v vs n
    (hn : n < env.length) (hv : HOL.EL n env = bvlSem.list_to_v (v::vs)) :
    bviSem.evaluate ([.Op (.MemOp .El) [.Op (.IntOp (.Const 1)) [],.Var n]],env,s) =
      (.Rval [bvlSem.list_to_v vs],s) := by
  apply evaluate_op_same s env _ _ [.Number 1,bvlSem.list_to_v (v::vs)]
  · apply evaluate_cons_same
    · exact evaluate_const_one s env
    · simp only [bviSem.evaluate.eq_3,hn,if_pos,hv]
  · simp [List.reverse_cons,bviSem.do_app,bviSem.do_app_aux,bvlSem.do_app,
      bviSem.bvl_to_bvi,bviSem.bvi_to_bvl,bvlSem.list_to_v,HOL.EL,HOL.HD,HOL.TL,
      show HOL.Num 1 = 1 from num_nat 1]

theorem evaluate_small_add {κ φ : Type} (s : bviSem.state κ φ) env n w len witness index
    (hi : index < env.length) (hw : witness < env.length)
    (hv : HOL.EL index env = .Number (Int.ofNat n)) (he : HOL.EL witness env = w)
    (hl : bvlSem.smallnum_witness_length s.refs w = some len)
    (ha : backendProps.bounded_smallnum_app (some len) .SmallAdd 1 (Int.ofNat n) =
      some (.inl (Int.ofNat (n+1)))) :
    bviSem.evaluate ([.Op (.IntOp (.Smallnum .SmallAdd))
        [.Var witness,.Var index,.Op (.IntOp (.Const 1)) []]],env,s) =
      (.Rval [.Number (Int.ofNat (n+1))],s) := by
  apply evaluate_op_same s env _ _ [w,.Number (Int.ofNat n),.Number 1]
  · apply evaluate_cons_same
    · simp only [bviSem.evaluate.eq_3,hw,if_pos,he]
    · apply evaluate_cons_same
      · simp only [bviSem.evaluate.eq_3,hi,if_pos,hv]
      · exact evaluate_const_one s env
  · have ha' := ha
    simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one] at ha'
    simp [bviSem.do_app,bviSem.do_app_aux,bvlSem.do_app,
      bviSem.bvl_to_bvi,bviSem.bvi_to_bvl,hl,ha']

theorem evaluate_const_zero {κ φ : Type} (s : bviSem.state κ φ) env :
    bviSem.evaluate ([.Op (.IntOp (.Const 0)) []],env,s) = (.Rval [.Number 0],s) := by
  apply evaluate_op_same s env _ _ []
  · exact bviSem.evaluate.eq_1 _ _
  · simp [bviSem.do_app,bviSem.do_app_aux,backend_common.small_enough_int]

theorem evaluate_head {κ φ : Type} (s : bviSem.state κ φ) env v vs n
    (hn : n < env.length) (hv : HOL.EL n env = bvlSem.list_to_v (v::vs)) :
    bviSem.evaluate ([.Op (.MemOp .El) [.Op (.IntOp (.Const 0)) [],.Var n]],env,s) =
      (.Rval [v],s) := by
  apply evaluate_op_same s env _ _ [.Number 0,bvlSem.list_to_v (v::vs)]
  · apply evaluate_cons_same
    · exact evaluate_const_zero s env
    · simp only [bviSem.evaluate.eq_3,hn,if_pos,hv]
  · simp [List.reverse_cons,bviSem.do_app,bviSem.do_app_aux,bvlSem.do_app,
      bviSem.bvl_to_bvi,bviSem.bvi_to_bvl,bvlSem.list_to_v,HOL.EL,HOL.HD,HOL.TL,
      show HOL.Num 0 = 0 from num_nat 0]

theorem evaluate_lengthbyte {κ φ : Type} (s : bviSem.state κ φ) env e b p fl bs
    (he : bviSem.evaluate ([e],env,s) = (.Rval [.RefPtr b p],s))
    (hr : HOL.FLOOKUP s.refs p = some (.ByteArray fl bs)) :
    bviSem.evaluate ([.Op (.MemOp .LengthByte) [e]],env,s) =
      (.Rval [.Number (Int.ofNat bs.length)],s) := by
  apply evaluate_op_same s env _ _ [.RefPtr b p] _ he
  simp [bviSem.do_app,bviSem.do_app_aux,bvlSem.do_app,
    bviSem.bvl_to_bvi,bviSem.bvi_to_bvl,hr]

theorem evaluate_add {κ φ : Type} (s : bviSem.state κ φ) env e f (m n : Nat)
    (he : bviSem.evaluate ([e],env,s) = (.Rval [.Number (Int.ofNat m)],s))
    (hf : bviSem.evaluate ([f],env,s) = (.Rval [.Number (Int.ofNat n)],s)) :
    bviSem.evaluate ([.Op (.IntOp .Add) [e,f]],env,s) =
      (.Rval [.Number (Int.ofNat (m+n))],s) := by
  apply evaluate_op_same s env _ _ [.Number (Int.ofNat m),.Number (Int.ofNat n)] _
    (evaluate_cons_same s env _ _ _ _ he hf)
  simp [bviSem.do_app,bviSem.do_app_aux,bvlSem.do_app,
    bvlSem.do_int_app,bviSem.bvl_to_bvi,bviSem.bvi_to_bvl,Int.add_comm]

theorem fupdate_same {α β : Type} (r : HOL.fmap α β) p v
    (h : HOL.FLOOKUP r p = some v) : HOL.FUPDATE r (p,v) = r := by
  apply _root_.Aux.fmap_ext
  intro k
  by_cases hk : k = p
  · subst k
    simpa [HOL.FUPDATE,HOL.FLOOKUP] using h.symm
  · simp [HOL.FUPDATE,hk]

theorem list_reverse_induction {α : Type} (P : List α → Prop)
    (h0 : P []) (hs : ∀ xs x, P xs → P (xs++[x])) (xs : List α) : P xs := by
  have h : ∀ ys : List α, P ys.reverse := by
    intro ys
    induction ys with
    | nil => exact h0
    | cons y ys ih => simpa using hs ys.reverse y ih
  simpa using h xs.reverse

theorem el_append_length {α : Type} [Nonempty α] (xs : List α) (x : α) ys :
    HOL.EL xs.length (xs ++ x::ys) = x := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simpa [HOL.EL,HOL.TL] using ih

theorem evaluate_let_same {κ φ : Type} (s : bviSem.state κ φ) env xs e vs
    (he : bviSem.evaluate (xs,env,s) = (.Rval vs,s)) :
    bviSem.evaluate ([.Let xs e],env,s) = bviSem.evaluate ([e],vs++env,s) := by
  rw [bviSem.evaluate.eq_5,he,fix_clock_same]

theorem evaluate_equal_zero {κ φ : Type} (s : bviSem.state κ φ) env n k
    (hn : k < env.length) (hv : HOL.EL k env = .Number (Int.ofNat n)) :
    bviSem.evaluate ([.Op (.BlockOp (.EqualConst (.Int 0))) [.Var k]],env,s) =
      (.Rval [bvlSem.Boolv (n=0)],s) := by
  apply evaluate_op_same s env _ _ [.Number (Int.ofNat n)] _
  · simp only [bviSem.evaluate.eq_3,hn,if_pos,hv]
  · simp [bviSem.do_app,bviSem.do_app_aux,bvlSem.do_app,
      bviSem.bvl_to_bvi,bviSem.bvi_to_bvl,eq_comm]

theorem evaluate_small_sub {κ φ : Type} (s : bviSem.state κ φ) env n w len witness index
    (hi : index < env.length) (hw : witness < env.length)
    (hv : HOL.EL index env = .Number (Int.ofNat (n+1))) (he : HOL.EL witness env = w)
    (hl : bvlSem.smallnum_witness_length s.refs w = some len)
    (ha : backendProps.bounded_smallnum_app (some len) .SmallSub (Int.ofNat (n+1)) 1 =
      some (.inl (Int.ofNat n))) :
    bviSem.evaluate ([.Op (.IntOp (.Smallnum .SmallSub))
        [.Var witness,.Op (.IntOp (.Const 1)) [],.Var index]],env,s) =
      (.Rval [.Number (Int.ofNat n)],s) := by
  apply evaluate_op_same s env _ _ [w,.Number 1,.Number (Int.ofNat (n+1))]
  · apply evaluate_cons_same
    · simp only [bviSem.evaluate.eq_3,hw,if_pos,he]
    · apply evaluate_cons_same
      · exact evaluate_const_one s env
      · simp only [bviSem.evaluate.eq_3,hi,if_pos,hv]
  · simp [bviSem.do_app,bviSem.do_app_aux,bvlSem.do_app,
      bviSem.bvl_to_bvi,bviSem.bvi_to_bvl,hl,
      show backendProps.bounded_smallnum_app (some len) .SmallSub ((n:Int)+1) 1 =
        some (.inl (Int.ofNat n)) from by simpa using ha]

theorem evaluate_derefbyte {κ φ : Type} (s : bviSem.state κ φ) env p b fl bs w rest i k
    (hi : i < env.length) (hk : k < env.length)
    (hv : HOL.EL i env = .Number (Int.ofNat bs.length)) (hp : HOL.EL k env = .RefPtr b p)
    (hr : HOL.FLOOKUP s.refs p = some (.ByteArray fl (bs++w::rest))) :
    bviSem.evaluate ([.Op (.MemOp .DerefByte) [.Var i,.Var k]],env,s) =
      (.Rval [.Number (Int.ofNat (HOL.w2n w))],s) := by
  apply evaluate_op_same s env _ _ [.Number (Int.ofNat bs.length),.RefPtr b p]
  · apply evaluate_cons_same <;> simp only [bviSem.evaluate.eq_3,hi,hk,if_pos,hv,hp]
  · have hb : (bs.length:Int) < (bs++w::rest).length := by simp; omega
    simp only [List.length_append,List.length_cons,Int.natCast_add,Int.natCast_one] at hb
    simp [bviSem.do_app,bviSem.do_app_aux,bvlSem.do_app,
      bviSem.bvl_to_bvi,bviSem.bvi_to_bvl,hr,hb,
      show HOL.Num (bs.length:Int) = bs.length from num_nat bs.length,el_append_length]

theorem evaluate_list_cons {κ φ : Type} (s : bviSem.state κ φ) env v vs i k
    (hi : i < env.length) (hk : k < env.length)
    (hv : HOL.EL i env = bvlSem.list_to_v vs) (hp : HOL.EL k env = v) :
    bviSem.evaluate ([.Op (.BlockOp (.Cons 0)) [.Var i,.Var k]],env,s) =
      (.Rval [bvlSem.list_to_v (v::vs)],s) := by
  apply evaluate_op_same s env _ _ [bvlSem.list_to_v vs,v]
  · apply evaluate_cons_same <;> simp only [bviSem.evaluate.eq_3,hi,hk,if_pos,hv,hp]
  · simp [bviSem.do_app,bviSem.do_app_aux,bvlSem.do_app,
      bviSem.bvl_to_bvi,bviSem.bvi_to_bvl,bvlSem.list_to_v,backend_common.cons_tag]

theorem lupdate_length {α : Type} (x : α) n (xs : List α) :
    (HOL.LUPDATE x n xs).length = xs.length := by
  induction n generalizing xs with
  | zero => cases xs <;> simp [HOL.LUPDATE]
  | succ n ih => cases xs <;> simp [HOL.LUPDATE,ih]

theorem take_lupdate_succ {α : Type} (x : α) n (xs : List α) (h : n < xs.length) :
    (HOL.LUPDATE x n xs).take (n+1) = xs.take n ++ [x] := by
  induction n generalizing xs with
  | zero => cases xs <;> simp_all [HOL.LUPDATE]
  | succ n ih =>
    cases xs with
    | nil => simp at h
    | cons y ys => simpa [HOL.LUPDATE] using ih ys (by simp at h; omega)

theorem fupdate_overwrite {α β : Type} (r : HOL.fmap α β) p v w :
    HOL.FUPDATE (HOL.FUPDATE r (p,v)) (p,w) = HOL.FUPDATE r (p,w) := by
  apply _root_.Aux.fmap_ext
  intro k
  by_cases hk : k=p <;> simp [HOL.FUPDATE,hk]

theorem evaluate_let_to {κ φ : Type} (s t : bviSem.state κ φ) env xs e vs
    (he : bviSem.evaluate (xs,env,s) = (.Rval vs,t)) (ht : t.clock ≤ s.clock) :
    bviSem.evaluate ([.Let xs e],env,s) = bviSem.evaluate ([e],vs++env,t) := by
  rw [bviSem.evaluate.eq_5,he]
  simp only [bviSem.fix_clock,Nat.min_eq_right ht]

theorem evaluate_op_to {κ φ : Type} (s t : bviSem.state κ φ) env op args vs v
    (ha : bviSem.evaluate (args,env,s) = (.Rval vs,s))
    (hb : bviSem.do_app op vs.reverse s = .Rval (v,t)) :
    bviSem.evaluate ([.Op op args],env,s) = (.Rval [v],t) := by
  rw [bviSem.evaluate.eq_8,ha,fix_clock_same]
  dsimp only
  rw [hb]

theorem evaluate_updatebyte {κ φ : Type} (s : bviSem.state κ φ) env p b fl bs n v e i k
    (he : bviSem.evaluate ([e],env,s) = (.Rval [.Number (Int.ofNat v)],s))
    (hi : i < env.length) (hk : k < env.length)
    (hv : HOL.EL i env = .Number (Int.ofNat n)) (hp : HOL.EL k env = .RefPtr b p)
    (hr : HOL.FLOOKUP s.refs p = some (.ByteArray fl bs))
    (hn : n < bs.length) (hb : v < 256) :
    bviSem.evaluate ([.Op (.MemOp .UpdateByte) [e,.Var i,.Var k]],env,s) =
      (.Rval [bvlSem.Unit],{s with refs := HOL.FUPDATE s.refs (p,.ByteArray fl (HOL.LUPDATE (HOL.n2w v) n bs))}) := by
  apply evaluate_op_to s _ env _ _ [.Number (Int.ofNat v),.Number (Int.ofNat n),.RefPtr b p]
  · apply evaluate_cons_same s env _ _ _ _ he
    apply evaluate_cons_same <;> simp only [bviSem.evaluate.eq_3,hi,hk,if_pos,hv,hp]
  · have hw : ∃ w : HOL.word8, (v:Int) = (HOL.w2n w:Int) := by
      refine ⟨HOL.n2w v,?_⟩
      simp [HOL.w2n,HOL.n2w,_root_.Aux.dimindex_8,Nat.mod_eq_of_lt hb]
    simp [bviSem.do_app,bviSem.do_app_aux,bvlSem.do_app,
      bviSem.bvl_to_bvi,bviSem.bvi_to_bvl,hr,hn,hw,
      show HOL.Num (n:Int) = n from num_nat n,
      HOL.i2w,show ¬ (v:Int)<0 from by omega,
      show HOL.Num (v:Int) = v from num_nat v]

theorem evaluate_small_add_vars {κ φ : Type} (s : bviSem.state κ φ) env m n w len wi mi ni
    (hw : wi < env.length) (hm : mi < env.length) (hn : ni < env.length)
    (vw : HOL.EL wi env = w) (vm : HOL.EL mi env = .Number (Int.ofNat m))
    (vn : HOL.EL ni env = .Number (Int.ofNat n))
    (hl : bvlSem.smallnum_witness_length s.refs w = some len)
    (ha : backendProps.bounded_smallnum_app (some len) .SmallAdd (Int.ofNat n) (Int.ofNat m) =
      some (.inl (Int.ofNat (m+n)))) :
    bviSem.evaluate ([.Op (.IntOp (.Smallnum .SmallAdd)) [.Var wi,.Var mi,.Var ni]],env,s) =
      (.Rval [.Number (Int.ofNat (m+n))],s) := by
  apply evaluate_op_same s env _ _ [w,.Number (Int.ofNat m),.Number (Int.ofNat n)]
  · apply evaluate_cons_same
    · simp only [bviSem.evaluate.eq_3,hw,if_pos,vw]
    · apply evaluate_cons_same <;> simp only [bviSem.evaluate.eq_3,hm,hn,if_pos,vm,vn]
  · have ha' := ha
    simp only [Int.ofNat_eq_natCast,Int.natCast_add] at ha'
    simp [bviSem.do_app,bviSem.do_app_aux,bvlSem.do_app,
      bviSem.bvl_to_bvi,bviSem.bvi_to_bvl,hl,ha']

theorem copy_array_prefix {α : Type} (src pre rest : List α) (h : src.length ≤ rest.length) :
    semanticPrimitives.copy_array (src,0) (Int.ofNat src.length)
      (some (pre++rest,Int.ofNat pre.length)) = some (pre++src++rest.drop src.length) := by
  have h0 : HOL.Num 0 = 0 := num_nat 0
  have hn (n : Nat) : HOL.Num (n:Int) = n := num_nat n
  have hnon (n : Nat) : ¬(n:Int)<0 := by omega
  simp only [semanticPrimitives.copy_array,HOL.I,Int.ofNat_eq_natCast,Int.zero_add,
    ← Int.natCast_add,HOL.ABS,hnon,if_false,hn,h0,false_or]
  simp [HOL.LENGTH,HOL.TAKE,HOL.DROP,h0,List.take_left,List.drop_append,
    List.drop_eq_nil_of_le (show pre.length ≤ pre.length+src.length by omega),
    show ¬pre.length+rest.length < pre.length+src.length from by omega]

theorem evaluate_copybyte {κ φ : Type} (s : bviSem.state κ φ) env src dst b fl bs pre rest di dn ln si
    (hdi : di < env.length) (hdn : dn < env.length) (hln : ln < env.length) (hsi : si < env.length)
    (vdi : HOL.EL di env = .Number (Int.ofNat pre.length)) (vdn : HOL.EL dn env = .RefPtr b dst)
    (vln : HOL.EL ln env = .Number (Int.ofNat bs.length)) (vsi : HOL.EL si env = .RefPtr True src)
    (hs : HOL.FLOOKUP s.refs src = some (.ByteArray True bs))
    (hd : HOL.FLOOKUP s.refs dst = some (.ByteArray fl (pre++rest)))
    (hb : bs.length ≤ rest.length) :
    bviSem.evaluate ([.Op (.MemOp (.CopyByte False))
        [.Var di,.Var dn,.Var ln,.Op (.IntOp (.Const 0)) [],.Var si]],env,s) =
      (.Rval [bvlSem.Unit],{s with refs := HOL.FUPDATE s.refs (dst,.ByteArray fl (pre++bs++rest.drop bs.length))}) := by
  apply evaluate_op_to s _ env _ _ [.Number (Int.ofNat pre.length),.RefPtr b dst,
    .Number (Int.ofNat bs.length),.Number 0,.RefPtr True src]
  · apply evaluate_cons_same
    · simp only [bviSem.evaluate.eq_3,hdi,if_pos,vdi]
    · apply evaluate_cons_same
      · simp only [bviSem.evaluate.eq_3,hdn,if_pos,vdn]
      · apply evaluate_cons_same
        · simp only [bviSem.evaluate.eq_3,hln,if_pos,vln]
        · apply evaluate_cons_same
          · exact evaluate_const_zero s env
          · simp only [bviSem.evaluate.eq_3,hsi,if_pos,vsi]
  · have hc := copy_array_prefix bs pre rest hb
    simp only [Int.ofNat_eq_natCast] at hc
    simp [bviSem.do_app,bviSem.do_app_aux,bvlSem.do_app,
      bviSem.bvl_to_bvi,bviSem.bvi_to_bvl,hs,hd,hc]

end Aux.M11PartB
