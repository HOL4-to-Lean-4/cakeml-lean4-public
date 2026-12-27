import CakeML.Aux.M17PartW.Base
open Classical
noncomputable section
namespace Aux.M17PartW
open HOL bvi_to_data
open semanticPrimitives (Rerr Rval Rabort Rraise Rtype_error Rtimeout_error Rffi_error)
open bviSem (Ret Exn)
open sptree (lookup)
variable {α β : Type}

abbrev Stk := List dataSem.stack

def catchAt (stk : Stk) (h : Nat) : Option (Loc × Stk × Nat × Option Nat) :=
  if h < stk.length then
    match LASTN (h+1) stk with
    | .Exc ss l i :: xs => some (l,xs,i,ss)
    | _ => none
  else none

def Ready (t : D α β) := catchAt t.stack t.handler ≠ none
def Jump (t u : D α β) := ∃ ss, catchAt t.stack t.handler = some (u.locals,u.stack,u.handler,ss)
def Same (t u : D α β) := t.stack = u.stack ∧ t.handler = u.handler

variable {m : Model} {s s' : B α β} {t u w : D α β} {n i j : Nat}
  {env vs : List W} {live corr ks js : Names} {r : BR} {tail : Prop}
  {p q : dataLang.prog} {d : DR}

theorem jump_eq (t : D α β) :
    dataSem.jump_exc t = (catchAt t.stack t.handler).map fun (l,st,h,ss) =>
      {t with locals := l, stack := st, handler := h, locals_size := ss} := by
  unfold dataSem.jump_exc catchAt
  split
  · cases LASTN _ t.stack with
    | nil => rfl
    | cons x xs => cases x <;> rfl
  · rfl

theorem ready_iff : Ready t ↔ dataSem.jump_exc t ≠ none := by
  simp [Ready, jump_eq]

theorem Jump.spec (h : Jump t u) :
    ∃ ss, dataSem.jump_exc {u with stack := t.stack, handler := t.handler} =
      some {u with locals_size := ss} := by
  obtain ⟨ss,e⟩ := h
  exact ⟨ss, by rw [jump_eq]; simp only [e, Option.map_some]⟩

theorem Same.ready (h : Same t u) : Ready t → Ready u := by
  unfold Ready
  rw [h.1,h.2]; exact id

theorem Same.trans (a : Same t u) (b : Same u w) : Same t w := ⟨a.1.trans b.1,a.2.trans b.2⟩

theorem Same.jump (a : Same t u) (b : Jump u w) : Jump t w := by
  unfold Jump
  rw [a.1,a.2]; exact b

theorem Rel.dec (h : Rel m s t) (n : Nat) : Rel m (bviSem.dec_clock n s) {t with clock := t.clock - n} :=
  ⟨congrArg (· - n) h.1,h.2⟩

theorem Rel.flush (h : Rel m s t) (b : Prop) : Rel m s (dataSem.flush_state b t) := by
  unfold dataSem.flush_state; split <;> exact h

theorem Rel.pop (h : Rel m s t) (e : Ready t) :
    ∃ u, dataSem.jump_exc t = some u ∧ Rel m s u ∧ Jump t u := by
  obtain ⟨⟨l,st,i,ss⟩,he⟩ := Option.ne_none_iff_exists'.mp e
  rw [jump_eq, he, Option.map_some]
  exact ⟨_,rfl,h,ss,he⟩

structure Init (m : Model) (s : B α β) (t : D α β) (n : Nat) (env : List W) (corr live : Names) : Prop where
  rel : Rel m s t
  bound : Bound t.locals n
  vars : Corr m t.locals corr env
  has : Has t.locals live

theorem Init.all (a : Init m s t n env corr live) : Has t.locals (live ++ corr) := by
  intro k hk
  exact (List.mem_append.mp hk).elim (a.has k) (a.vars.has k)

theorem Init.mono (a : Init m s t n env corr live) (le : n ≤ i) : Init m s t i env corr live :=
  {a with bound := a.bound.mono le}

structure Frame (t u : D α β) (ks : Names) (i : Nat) : Prop where
  same : Same t u
  keep : Keep t.locals u.locals ks
  bound : Bound u.locals i

theorem Frame.refl (b : Bound t.locals n) : Frame t t ks n :=
  ⟨⟨rfl,rfl⟩, fun _ _ => rfl,b⟩

theorem Frame.sub (a : Frame t u ks i) (b : ∀ k ∈ js, k ∈ ks) : Frame t u js i :=
  {a with keep := fun k hk => a.keep k (b k hk)}

theorem Frame.trans (a : Frame t u ks i) (b : Frame u w ks j) : Frame t w ks j :=
  ⟨a.same.trans b.same,fun k hk => (b.keep k hk).trans (a.keep k hk),b.bound⟩

theorem Frame.has (a : Frame t u ks i) (b : Has t.locals ks) : Has u.locals ks := by
  intro k hk; rw [a.keep k hk]; exact b k hk

theorem Frame.next (a : Frame t u (live ++ corr) i) (b : Init m s t n env corr live)
    (h : Rel m s' u) : Init m s' u i env corr live :=
  ⟨h,a.bound,b.vars.keep (fun k hk => a.keep k (by simp [hk])),
    fun k hk => a.has b.all k (by simp [hk])⟩

theorem Frame.write (a : Frame t u ks i) (h : Has t.locals ks) (x : V) :
    Frame t (dataSem.set_var i x u) ks (i+1) :=
  a.trans ⟨⟨rfl,rfl⟩, Keep.insert a.bound (a.has h) x,a.bound.insert x⟩

theorem written (k : Nat) (x : V) (t : D α β) : Corr m (dataSem.set_var k x t).locals [k] [m.val x] :=
  corr_cons.mpr ⟨by simp [dataSem.set_var, Aux.lookup_insert_same],Corr.nil⟩

inductive Done (m : Model) (tail : Prop) (t u : D α β) : BR → DR → Prop
  | value (xs : List V) : tail → Same t u → Done m tail t u (Rval (xs.map m.val)) (Rval xs)
  | ret (xs : List V) : Same t u → Done m tail t u (Rerr (Rraise (Ret (xs.map m.val)))) (Rval xs)
  | exn (x : V) : Jump t u → Done m tail t u (Rerr (Rraise (Exn (m.val x)))) (Rerr (Rraise x))
  | abort (e) : Done m tail t u (Rerr (Rabort e)) (Rerr (Rabort e))

def Good (t : D α β) (r : BR) : Prop :=
  r ≠ Rerr (Rabort Rtype_error) ∧ ((∃ v, r = Rerr (Rraise (Exn v))) → Ready t)

theorem Good.next (g : Good t r) (a : Same t u) : Good u r :=
  ⟨g.1, fun e => a.ready (g.2 e)⟩

theorem val_good : Good t (Rval vs) := by simp [Good]

def Run (m : Model) (tail : Prop) (t : D α β) (ks : Names) (r : BR) (s : B α β)
    (p : dataLang.prog) (js : Names) (i : Nat) :=
  ∃ u, Rel m s u ∧
    ((∃ vs, r = Rval vs ∧ ¬tail ∧ dataSem.evaluate (p,t) = (none,u) ∧
       Frame t u ks i ∧ Corr m u.locals js vs) ∨
     (∃ d, dataSem.evaluate (p,t) = (some d,u) ∧ Done m tail t u r d))

def Sim (m : Model) (xs : List bvi.exp) (env : List W) (s : B α β) :=
  ∀ {r s' t n corr tail live p js i}, bviSem.evaluate (xs,env,s) = (r,s') →
    Init m s t n env corr live → (xs.length ≠ 1 → ¬tail) → Good t r →
    compile n corr tail live xs = (p,js,i) → Run m tail t (live ++ corr) r s' p js i

theorem Run.done (h : Rel m s u) (e : dataSem.evaluate (p,t) = (some d,u)) (a : Done m tail t u r d) :
    Run m tail t ks r s p js i := ⟨u,h,.inr ⟨d,e,a⟩⟩

theorem Run.val (h : Rel m s u) (nt : ¬tail) (e : dataSem.evaluate (p,t) = (none,u))
    (a : Frame t u ks i) (c : Corr m u.locals js vs) :
    Run m tail t ks (Rval vs) s p js i := ⟨u,h,.inl ⟨vs,rfl,nt,e,a,c⟩⟩

theorem Run.normal (h : Run m False t ks (Rval vs) s p js i) :
    ∃ u, Rel m s u ∧ dataSem.evaluate (p,t) = (none,u) ∧ Frame t u ks i ∧ Corr m u.locals js vs := by
  obtain ⟨u,a,⟨_,h,_,e,b,c⟩|⟨_,_,d⟩⟩ := h
  · cases h; exact ⟨u,a,e,b,c⟩
  · cases d; contradiction

theorem Run.stop (h : Run m tail t ks r s p js i)
    (a : ∀ vs, r = Rval vs → tail) :
    ∃ u d, Rel m s u ∧ dataSem.evaluate (p,t) = (some d,u) ∧ Done m tail t u r d := by
  obtain ⟨u,b,⟨xs,e,c,_⟩|⟨d,e,c⟩⟩ := h
  · exact (c (a xs e)).elim
  exact ⟨u,d,b,e,c⟩

theorem Done.prev (h : Done m tail u w r d) (a : Same t u) : Done m tail t w r d := by
  cases h with
  | value xs ht f => exact .value xs ht (a.trans f)
  | ret xs f => exact .ret xs (a.trans f)
  | exn x f => exact .exn x (a.jump f)
  | abort e => exact .abort e

theorem Run.congr (h : Run m tail t ks r s p js i) (e : dataSem.evaluate (q,t) = dataSem.evaluate (p,t)) :
    Run m tail t ks r s q js i := by
  unfold Run; rw [e]; exact h

theorem Run.pre (h : Run m tail u ks r s q js i) (e : dataSem.evaluate (p,t) = (none,u))
    (a : Frame t u ks n) : Run m tail t ks r s (.Seq p q) js i := by
  obtain ⟨w,b,⟨xs,rfl,nt,f,g,c⟩|⟨d,f,c⟩⟩ := h
  · exact Run.val b nt (by simp [seq_eval,e,f]) (a.trans g) c
  exact Run.done b (by simp [seq_eval,e,f]) (c.prev a.same)

theorem Run.sub (h : Run m tail t ks r s p js i) {ls : Names}
    (a : ∀ k ∈ ls, k ∈ ks) : Run m tail t ls r s p js i := by
  obtain ⟨w,b,⟨xs,rfl,nt,f,g,c⟩|z⟩ := h
  · exact Run.val b nt f (g.sub a) c
  exact ⟨w,b,.inr z⟩

theorem Run.err {e} {tail' : Prop} (h : Run m tail t ks (Rerr e) s p js i) :
    Run m tail' t ks (Rerr e) s (.Seq p q) corr j := by
  obtain ⟨u,d,b,f,c⟩ := h.stop (by simp)
  refine Run.done (d := d) b (by simp [seq_eval,f]) ?_
  cases c with
  | ret xs hst => exact .ret xs hst
  | exn x hj => exact .exn x hj
  | abort a => exact .abort a

end Aux.M17PartW
