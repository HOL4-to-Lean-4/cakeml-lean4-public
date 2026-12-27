import CakeML.Aux.M17PartW.Locals
open Classical
noncomputable section
namespace Aux.M17PartW
open HOL bvi_to_data
open semanticPrimitives (Rerr Rval Rabort Rraise Rtype_error Rtimeout_error Rffi_error)
open bviSem (Ret Exn)
open sptree (lookup)
variable {α β : Type}

variable {m : Model} {s s' : B α β} {t u w : D α β} {n i j : Nat}
  {env vs : List W} {live corr ks js : Names} {r : BR} {tail : Prop}
  {p q : dataLang.prog} {d : DR} {x y z : bvi.exp} {xs : List bvi.exp}

structure Laws (m : Model) (α β : Type) : Prop where
  bool : ∀ z b, dataSem.isBool b z = (bvlSem.Boolv b = m.val z)
  thunk : ∀ (s : B α β) t z ev v, Rel m s t ∧
    bviSem.dest_thunk (m.val z) s.refs = .IsThunk ev v →
    ∃ v', dataSem.dest_thunk z t.refs = .IsThunk ev v' ∧ m.val v' = v
  find : ∀ (s : B α β) t dest (a : List V) args x, Rel m s t ∧
    bvlSem.find_code dest (a.map m.val) s.code = some (args,x) →
    ∃ a' ss, args = a'.map m.val ∧
      dataSem.find_code dest a t.code t.stack_frame_sizes = some (a',compile_exp a'.length x,ss)
  opt : ∀ p (s : D α β), (dataSem.evaluate (p,s)).1 ≠ some (Rerr (Rabort Rtype_error)) ∧
      (dataSem.evaluate (p,s)).1 ≠ none →
    ∃ safe peak smx ls, dataSem.evaluate (optimise p,s) =
      PAIR_MAP I (fun u => {u with locals_size := ls, stack_max := smx, safe_for_space := safe, peak_heap_length := peak}) (dataSem.evaluate (p,s))
  rets : ∀ k (vs env : List W) (s : B α β), vs.length = k →
    bviSem.evaluate ([.Return (GENLIST bvi.Var k)],vs ++ env,s) = (Rerr (Rraise (Ret vs)),s)

def Callee (m : Model) (args : List V) (x : bvi.exp) (s : B α β) (r : BR) (s' : B α β) :=
  ∀ {t : D α β} (ss : Option Nat), Rel m s t → Good t r →
    ∃ u d, Rel m s' u ∧ dataSem.evaluate (compile_exp args.length x,dataSem.call_env args ss t) =
      (some d,u) ∧ Done m True t u r d

theorem callee {args : List V} (laws : Laws m α β) (ih : Sim m [x] (args.map m.val) s)
    (ev : bviSem.evaluate ([x],args.map m.val,s) = (r,s')) : Callee m args x s r s' := by
  intro t ss h g
  obtain ⟨p,js,k,hk⟩ := compiled args.length (COUNT_LIST args.length) True [] [x]
  obtain ⟨a,b⟩ := entry (m := m) args
  have ini : Init m s (dataSem.call_env args ss t) args.length (args.map m.val)
      (COUNT_LIST args.length) [] := ⟨h,a,b,by simp [Has]⟩
  obtain ⟨u,d,hr,f,done⟩ := (ih ev ini (by simp) g hk).stop (by simp)
  have nd : d ≠ Rerr (Rabort Rtype_error) := by
    intro e; subst d; cases done; exact g.1 rfl
  obtain ⟨safe,peak,smx,ls,ho⟩ := laws.opt _ _ (by rw [f]; simp [nd])
  rw [f] at ho
  refine ⟨{u with locals_size := ls, stack_max := smx, safe_for_space := safe, peak_heap_length := peak},d,hr,?_,?_⟩
  · rw [compile_exp,hk]; exact ho
  · cases done with
    | value vs ht hs => exact .value vs ht hs
    | ret vs hs => exact .ret vs hs
    | exn v hj => exact .exn v hj
    | abort e => exact .abort e

theorem caught (l : Loc) (t : D α β) :
    catchAt (dataSem.push_env l True t).stack (dataSem.push_env l True t).handler =
      some (l,t.stack,t.handler,t.locals_size) := by
  simp [dataSem.push_env,catchAt,LENGTH,LASTN]
  rw [List.take_of_length_le (by simp)]
  simp

theorem uncaught (l : Loc) (t : D α β) (h : Ready t) :
    catchAt (dataSem.push_env l False t).stack (dataSem.push_env l False t).handler =
      catchAt t.stack t.handler := by
  have le : t.handler < t.stack.length := by
    apply Classical.byContradiction; intro hn
    simp [Ready,catchAt,hn] at h
  have hl : t.handler + 1 ≤ t.stack.reverse.length := by simpa using le
  simp [dataSem.push_env,catchAt,LASTN,le, Nat.lt_succ_of_lt le,List.take_append_of_le_length hl]

theorem pushGood {l : Loc} {b : Prop} (g : r ≠ Rerr (Rabort Rtype_error))
    (h : (∃ v, r = Rerr (Rraise (Exn v))) → ¬b → Ready t) :
    Good (dataSem.push_env l b (dataSem.dec_clock t)) r := by
  refine ⟨g,fun e => ?_⟩
  by_cases a : b
  · have := propext (iff_true_intro a)
    subst b; unfold Ready; rw [caught]; simp
  · have hb := propext (iff_false_intro a)
    subst b
    have ht := h e a
    unfold Ready
    rw [uncaught _ (dataSem.dec_clock t) ht]
    exact ht

theorem popFrame {l : Loc} {b : Prop} (h : Same (dataSem.push_env l b (dataSem.dec_clock t)) u)
    (hr : Rel m s u) (bd : Bound l n) (a : Keep t.locals l ks) :
    ∃ w, dataSem.pop_env u = some w ∧ Rel m s w ∧ Frame t w ks n := by
  obtain ⟨hs,hh⟩ := h
  rw [dataSem.pop_env,← hs]
  by_cases hb : b
  · simp only [dataSem.push_env, if_pos hb,dataSem.dec_clock]
    exact ⟨_,rfl,hr,⟨rfl,rfl⟩,a,bd⟩
  · simp only [dataSem.push_env, if_neg hb,dataSem.dec_clock]
    simp only [dataSem.push_env, if_neg hb,dataSem.dec_clock] at hh
    exact ⟨_,rfl,hr,⟨rfl,hh⟩,a,bd⟩

theorem handlerFrame {l : Loc} (h : Jump (dataSem.push_env l True (dataSem.dec_clock t)) u)
    (bd : Bound l n) (a : Keep t.locals l ks) : Frame t u ks n := by
  obtain ⟨ss,e⟩ := h
  rw [caught] at e
  simp only [Option.some.injEq,Prod.mk.injEq,dataSem.dec_clock] at e
  obtain ⟨rfl,h₁,h₂,_⟩ := e
  exact ⟨⟨h₁,h₂⟩,a,bd⟩

theorem dec_ticks (t : D α β) (i : Nat) :
    FUNPOW dataSem.dec_clock i t = {t with clock := t.clock - i} := by
  induction i generalizing t with
  | zero => rfl
  | succ i ih =>
    rw [FUNPOW,ih]
    simp [dataSem.dec_clock,Nat.sub_sub,Nat.add_comm]

theorem Run.ticks (le : n ≤ t.clock)
    (h : Run m tail {t with clock := t.clock - n} ks r s p js i) :
    Run m tail t ks r s (dataLang.mk_ticks n p) js i := by
  unfold Run
  rw [dataProps.evaluate_mk_ticks,if_neg (Nat.not_lt.mpr le),dec_ticks]
  obtain ⟨u,hr,⟨ys,rfl,nt,f,fr,c⟩|⟨d,f,c⟩⟩ := h
  · exact ⟨_,hr,.inl ⟨ys,rfl,nt,f,⟨fr.same,fr.keep,fr.bound⟩,c⟩⟩
  exact ⟨_,hr,.inr ⟨d,f,c.prev ⟨rfl,rfl⟩⟩⟩

end Aux.M17PartW
