import CakeML.Aux.M17PartW.Assign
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
open closLang (IntOp WordOp WordTest FFI)
open dataLang (op_requires_names op_space_reset)
variable {op : closLang.op} {zs : List V} {ns : Names}

theorem getKeep {l l' : Loc} (h : dataSem.get_vars js l = some zs) (a : Keep l l' js) :
    dataSem.get_vars js l' = some zs := by
  induction js generalizing zs with
  | nil => exact h
  | cons k ks ih =>
    simp only [dataSem.get_vars,dataSem.get_var] at h ⊢
    split at h <;> try contradiction
    next v hv =>
      rw [a k (by simp),hv]
      split at h <;> try contradiction
      next e => cases h; simp [ih e (fun j hj => a j (by simp [hj]))]

theorem assignNamed (ops : Ops m α β) (a : Init m s t n env corr live)
    (hn : Has t.locals ns) (hv : dataSem.get_vars js t.locals = some zs)
    (no : Normal op) (app : Applied m s op zs r s') (names : op_requires_names op) :
    Run m False t (live ++ corr) r s'
      (.Assign n op js (some (sptree.list_to_num_set (ns ++ live ++ corr)))) [n] (n+1) := by
  have hall : Has t.locals (ns ++ live ++ corr) := by
    rw [List.append_assoc]
    intro k hk; exact (List.mem_append.mp hk).elim (hn k) (a.all k)
  obtain ⟨l,hl,hb,hk⟩ := cut a.bound hall
  have fr : Frame t {t with locals := l} (live ++ corr) n :=
    ⟨⟨rfl,rfl⟩,fun k h => hk k (by rw [List.append_assoc]; simp [h]),hb⟩
  exact assignCore (u := {t with locals := l}) ops a.rel fr a.all no app hv
    (by simp only [dataSem.cut_state_opt,dataSem.cut_state,hl])
    (by simp [names,IS_NONE]) (by rw [namedSpace names]; omega)

theorem assignPlain (ops : Ops m α β) (a : Init m s t n env corr live)
    (hv : dataSem.get_vars js t.locals = some zs)
    (no : Normal op) (app : Applied m s op zs r s') (names : ¬ op_requires_names op)
    (space : data_space.op_space_req op js.length = 0) :
    Run m False t (live ++ corr) r s' (.Assign n op js none) [n] (n+1) :=
  assignCore ops a.rel (.refl a.bound) a.all no app hv rfl
    (by simp [names,IS_NONE]) (by rw [fetchLength hv,space]; omega)

theorem assignSpace (ops : Ops m α β) (a : Init m s t n env corr live)
    (hn : Has t.locals js) (hv : dataSem.get_vars js t.locals = some zs)
    (no : Normal op) (app : Applied m s op zs r s') (names : ¬ op_requires_names op) :
    Run m False t (live ++ corr) r s'
      (.Seq (.MakeSpace (data_space.op_space_req op js.length)
        (sptree.list_to_num_set (js ++ live ++ corr))) (.Assign n op js none)) [n] (n+1) := by
  have hall : Has t.locals (js ++ live ++ corr) := by
    rw [List.append_assoc]
    intro k hk; exact (List.mem_append.mp hk).elim (hn k) (a.all k)
  obtain ⟨l,hl,hb,hk⟩ := cut a.bound hall
  let u := dataSem.add_space {t with locals := l} (data_space.op_space_req op js.length)
  have fr : Frame t u (live ++ corr) n :=
    ⟨⟨rfl,rfl⟩,fun k h => hk k (by rw [List.append_assoc]; simp [h]),hb⟩
  have hv' : dataSem.get_vars js u.locals = some zs :=
    getKeep hv (fun k h => hk k (by simp [h]))
  refine Run.pre ?_ (by rw [dataSem.evaluate,hl]) fr
  exact assignCore (t := u) (u := u) ops a.rel (.refl fr.bound) (fr.has a.all) no app hv' rfl
    (by simp [names,IS_NONE]) (by rw [fetchLength hv']; exact Nat.le_refl _)

theorem appSwap {op' : closLang.op} (a : Applied m s op zs r s')
    (h : ∀ vs s, bviSem.do_app (κ := α) (φ := β) op vs s = bviSem.do_app op' vs.reverse s) :
    Applied m s op' zs.reverse r s' := by
  rcases a with ⟨v,e,rfl⟩|⟨i,x,rfl,e,rfl,rfl⟩
  · rw [h,← List.map_reverse] at e
    exact .inl ⟨_,e,rfl⟩
  · rw [h,← List.map_reverse] at e
    rcases bviProps.do_app_err _ _ _ _ e with he|⟨i',x',rfl,_⟩
    · cases he
    exact .inr ⟨_,_,rfl,e,rfl,rfl⟩

theorem runAssign (ops : Ops m α β) (a : Init m s t n env corr live)
    (hn : Has t.locals js) (hv : dataSem.get_vars js t.locals = some zs)
    (app : Applied m s op zs r s') :
    Run m False t (live ++ corr) r s' (iAssign n op js live corr) [n] (n+1) := by
  have rev := dataProps.get_vars_reverse _ _ _ hv
  by_cases g : op = IntOp .Greater
  · subst op
    simp only [iAssign,op_requires_names,op_space_reset,true_or,↓reduceIte]
    exact assignNamed ops a hn rev (by simp [Normal]) (appSwap app gtSwap)
      (by simp [op_requires_names,op_space_reset])
  by_cases ge : op = IntOp .GreaterEq
  · subst op
    simp [iAssign,op_requires_names,op_space_reset,-List.append_assoc]
    exact assignNamed ops a hn rev (by simp [Normal]) (appSwap app geSwap)
      (by simp [op_requires_names,op_space_reset])
  by_cases w : op = WordOp (.WordTest .W8 (.Compare .Gt))
  · subst op
    simp [iAssign,op_requires_names,op_space_reset,data_space.op_space_req]
    exact assignPlain ops a rev (by simp [Normal]) (appSwap app wgtSwap)
      (by simp [op_requires_names,op_space_reset]) rfl
  by_cases we : op = WordOp (.WordTest .W8 (.Compare .Geq))
  · subst op
    simp [iAssign,op_requires_names,op_space_reset,data_space.op_space_req]
    exact assignPlain ops a rev (by simp [Normal]) (appSwap app wgeSwap)
      (by simp [op_requires_names,op_space_reset]) rfl
  have no : Normal op := ⟨g,ge,w,we⟩
  simp only [iAssign,g,ge,w,we,↓reduceIte,LENGTH]
  split
  next names => exact assignNamed ops a hn hv no app names
  next names =>
    split
    next h => exact assignPlain ops a hv no app names h
    exact assignSpace ops a hn hv no app names

theorem simOp (ops : Ops m α β) (op : closLang.op) (ih : Sim m xs env s) :
    Sim m [.Op op xs] env s := by
  intro r s' t n corr tail live p js i ev a sing g hc
  obtain ⟨c,ks,k,hk⟩ := compiled n corr False live xs
  rw [compile,hk] at hc; cases hc
  rw [bviSem.evaluate,bviSem.fix_clock_evaluate] at ev
  cases he : bviSem.evaluate (xs,env,s) with
  | mk res s₁ =>
    rw [he] at ev
    cases res with
    | Rerr e =>
      cases ev
      have bad := ih he a (by simp) g hk
      split
      · exact (Run.err (corr := []) (j := 0) (tail' := False) bad).err
      · exact bad.err
    | Rval vs =>
      obtain ⟨u,h,f,fr,corr'⟩ := (ih he a (by simp) val_good hk).normal
      obtain ⟨zs,hz,rfl⟩ := corr'.get
      have app : Applied m s₁ op zs.reverse r s' := by
        simp only [← List.map_reverse] at ev
        split at ev
        next err e =>
          cases ev
          rcases bviProps.do_app_err _ _ _ _ e with rfl|⟨i,x,rfl,rfl⟩
          · exact (g.1 rfl).elim
          exact .inr ⟨_,_,rfl,e,rfl,rfl⟩
        next v u e =>
          cases ev
          exact .inl ⟨_,e,rfl⟩
      have hn : Has u.locals ks.reverse := fun k hk => corr'.has k (by simpa using hk)
      have run := (runAssign ops (fr.next a h) hn (dataProps.get_vars_reverse _ _ _ hz) app).pre f fr
      by_cases ht : tail
      · have et := propext (iff_true_intro ht)
        subst tail
        rw [if_pos trivial]
        simpa only [↓reduceIte,REVERSE] using run.finish (tail := True)
      have et := propext (iff_false_intro ht)
      subst tail
      rw [if_neg (by simp)]
      exact run

end Aux.M17PartW
