import CakeML.Aux.M7PartC.Eval
import CakeML.Characteristic.Cf

noncomputable section
namespace Aux.M7PartC
open HOL mlstring ast «namespace» semanticPrimitives evaluate evaluateProps ml_prog
open cfHeapsBase cfStore cfApp cfNormalise cf set_sep Aux.M5PartD
open ml_translator hiding Eq And

variable {φ : Type} {p : ffi_proj φ} {env : sem_env v} {n k : mlstring}
  {a b : exp} {H : hprop} {Q : res → hprop} {x f : v}

theorem hRec (h : htriple_valid p a (write n x (write k (Recclosure env [(k,n,a)] k) env)) H Q) :
    app p (Recclosure env [(k,n,a)] k) [x] H Q := by
  rw [app]
  exact (app_basic_iff_htriple_valid _ _ _ _ _ _ _ (by
    simp [do_opapp, ALL_DISTINCT, MAP, find_recfun, build_rec_env, FOLDR, write])).mpr h

theorem hCall {args : List exp} {vs : List v}
    (hf : exp2v env a = some f) (hx : exp2v_list env args = some vs)
    (ha : app p f vs H Q) : htriple_valid p (applyArgs a args) env H Q := by
  apply applyMany _ _ hx
  intro s i k hs hi
  refine ⟨res.Val f,i,_,_,splitEmpty hs,⟨H,i,EMPTY,⟨?_,?_⟩,hi,rfl,ha⟩,s.clock,s,?_,rfl,rfl,rfl⟩
  · funext z; simp [UNION,EMPTY]
  · funext z; simp [INTER,EMPTY]
  · simpa [evaluate_ck] using exp2v_evaluate _ _ s _ hf

theorem hLet {R : v → hprop} {name : Option mlstring}
    (ha : htriple_valid p a env H (POSTv R))
    (hb : ∀ u, htriple_valid p b {env with v := nsOptBind name u env.v} (R u) Q) :
    htriple_valid p (Let name a b) env H Q := by
  intro s i k hs hi
  obtain ⟨r,j,g,u,h3,hj,he⟩ := ha s i k hs hi
  cases r <;> try exact False.elim hj.2
  rename_i x
  obtain ⟨m,t,ht,hty,hx,rfl⟩ := he
  obtain ⟨r,w,d,u,hu,hw,hr⟩ := hb x t _ _ (joinFrame h3) hj
  refine ⟨r,w,_,u,dropFrame h3.2.2.1 hu,hw,?_⟩
  refine shiftRun (exprStable (s := t) (e := {env with v := nsOptBind name x env.v}) (a := b))
    m t.clock hty hx ?_ hr
  intro l
  have hstep := evaluate_add_to_clock_lemma l [a] {s with clock := m} t _ env ht (by simp)
  simp only [exprRun,evaluate_ck,Nat.add_comm l]
  rw [evaluate,(fix_clock_evaluate _ _ _ []).1,hstep]
  rfl

theorem hBind {P : v → Prop} {name : Option mlstring}
    (ha : htriple_valid p a env H (POSTv fun u => STAR (set_sep.cond (P u)) H))
    (hb : ∀ u, P u → htriple_valid p b {env with v := nsOptBind name u env.v} H Q) :
    htriple_valid p (Let name a b) env H Q := by
  apply hLet ha
  rintro u s i k hs ⟨_,j,h,⟨rfl,hp⟩,hj⟩
  have : i = j := h.1.symm.trans (by funext z; simp [UNION,EMPTY])
  subst i
  exact hb u hp _ _ _ hs hj

theorem hValue {P : v → Prop} (hx : exp2v env a = some x) (hp : P x) :
    htriple_valid p a env H (POSTv fun u => STAR (set_sep.cond (P u)) H) := by
  intro s i k hs hi
  refine ⟨res.Val x,i,_,_,splitEmpty hs,⟨EMPTY,i,⟨?_,?_⟩,⟨rfl,hp⟩,hi⟩,s.clock,s,?_,rfl,rfl,rfl⟩
  · funext z; simp [UNION,EMPTY]
  · funext z; simp [INTER,EMPTY]
  · simpa [evaluate_ck] using exp2v_evaluate _ _ s _ hx

theorem hPure {P : v → Prop} (he : Eval env a P) :
    htriple_valid p a env H (POSTv fun u => STAR (set_sep.cond (P u)) H) := by
  intro s i k hs hi
  obtain ⟨z,more,po,⟨_,c,d,hr⟩,hz⟩ := he s.refs s.ptr_eq_oracle
  obtain ⟨c',d',hg⟩ := evaluate_ffi_etc_intro _ _ _ _ _ s
    ⟨hr,by simp,rfl,rfl,rfl,rfl,by simp,rfl⟩
  let t := {s with refs := s.refs ++ more, clock := d', ptr_eq_oracle := po}
  refine ⟨res.Val z,i,store2heap_aux (LENGTH s.refs) more,st2heap p t,?_,
    ⟨EMPTY,i,⟨?_,?_⟩,⟨rfl,hz⟩,hi⟩,c',t,hg,rfl,rfl,rfl⟩
  · have eq : st2heap p t = UNION (st2heap p s) (store2heap_aux (LENGTH s.refs) more) :=
      st2heap_with_refs_append p s s.refs more
    have dis : DISJOINT (st2heap p s) (store2heap_aux (LENGTH s.refs) more) := by
      funext u
      apply propext
      refine ⟨fun h => ?_,fun h => False.elim h⟩
      rcases h with ⟨ha,hb⟩
      cases u with
      | Mem n x =>
        rcases ha with he | he
        · exact Nat.not_le.mpr (store2heap_IN_LENGTH _ _ _ he) (store2heap_aux_IN_bound _ _ _ _ hb)
        · exact Mem_NOT_IN_ffi2heap _ _ _ _ he
      | FFI_split => exact FFI_split_NOT_IN_store2heap_aux _ _ hb
      | FFI_part => exact FFI_part_NOT_IN_store2heap_aux _ _ _ _ _ _ hb
      | FFI_full => exact FFI_full_NOT_IN_store2heap_aux _ _ _ hb
    rw [eq,← hs.1]
    rw [← hs.1] at dis
    refine ⟨?_,hs.2,?_,?_⟩ <;> funext z <;>
      have hd := congrFun dis z <;> simp [INTER,UNION,EMPTY] at hd ⊢ <;> grind only
  · funext z; simp [UNION,EMPTY]
  · funext z; simp [INTER,EMPTY]

theorem hCall1 (hf : exp2v env a = some f) (hx : exp2v env b = some x)
    (ha : app p f [x] H Q) : htriple_valid p (App Opapp [a,b]) env H Q :=
  hCall (args := [b]) hf (by simp [exp2v_list,hx]) ha

theorem heapSelected {env : sem_env v} (s : state φ) (w : v) (ps : List (pat × exp)) {xs d}
    (h : selectCase env s.refs w ps = some (xs,d)) :
    evaluate_match s env w ps bind_exn_v = evaluate s (push env xs) [d] := by
  induction ps with
  | nil => contradiction
  | cons hd ps ih =>
    obtain ⟨p,b⟩ := hd
    rw [selectCase] at h
    split at h <;> try contradiction
    rename_i hv
    have hd : ALL_DISTINCT (pat_bindings p) := by
      simp [valid] at hv
      generalize pat_bindings p = l at *
      clear h ih
      induction l <;> simp_all [ALL_DISTINCT]
    have hn : checkPat env s.refs w p ≠ Match_type_error := by intro he; rw [he] at h; contradiction
    rw [evaluate_match_def.2, if_pos hd, checkPat_sound _ _ _ hn]
    cases he : checkPat env s.refs w p <;> rw [he] at h
    · exact ih h
    · contradiction
    · cases h; rfl

theorem hMatch {ps : List (pat × exp)} {xs d}
    (h : getName env.v n = some x)
    (ok : ∀ rs, ready env rs x ps = true)
    (sel : ∀ rs, selectCase env rs x ps = some (xs,d))
    (body : htriple_valid p d (push env xs) H Q) :
    htriple_valid p (Mat (Var (Short n)) ps) env H Q := by
  refine validOfEval ?_ body
  intro s
  have hv : exp2v env (Var (Short n)) = some x := (lookup _ _).trans h
  rw [evaluate,(fix_clock_evaluate _ _ _ []).1,exp2v_evaluate _ _ _ _ hv]
  simp only [HD,if_pos (ready_sound _ _ _ (ok _))]
  exact heapSelected _ _ _ (sel _)

theorem hThen {P : v → Prop} {J : hprop} {name : Option mlstring}
    (ha : htriple_valid p a env H (POSTv fun u => STAR (set_sep.cond (P u)) J))
    (hb : ∀ u, P u → htriple_valid p b {env with v := nsOptBind name u env.v} J Q) :
    htriple_valid p (Let name a b) env H Q := by
  apply hLet ha
  rintro u s i k hs ⟨_,j,h,⟨rfl,hp⟩,hj⟩
  have : i = j := h.1.symm.trans (by funext z; simp [UNION,EMPTY])
  subst i
  exact hb u hp _ _ _ hs hj

def longName (ns : «namespace» mlstring mlstring v) (m n : mlstring) :=
  match ns with
  | .Bind _ ms => (findName m ms).bind (fun e => getName e n)

theorem longLookup (ns : «namespace» mlstring mlstring v) (m n : mlstring) :
    nsLookup ns (Long m (Short n)) = longName ns m n := by
  cases ns with
  | Bind xs ms =>
    have hh : ALOOKUP ms m = findName m ms := lookup (.Bind ms []) m
    simp only [nsLookup, longName, hh]
    cases findName m ms
    · rfl
    · exact lookup _ _

theorem longEval {m : mlstring} {P : v → Prop} (hp : P x) (hx : longName env.v m n = some x) :
    Eval env (Var (Long m (Short n))) P := by
  rw [Eval_Var_nsLookup, longLookup, hx]
  exact hp

end Aux.M7PartC
