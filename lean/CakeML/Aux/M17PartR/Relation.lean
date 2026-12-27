import CakeML.Aux.M17PartR.Recode
noncomputable section
namespace Aux.M17PartR
open Classical HOL dataSem
open semanticPrimitives (Rval Rerr result Rabort Rraise)
open backendProps (option_le)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {α β γ : Type}

def Frame : stack → stack → Prop
  | .Exc _ a n, .Exc _ b k => a = b ∧ n = k
  | .Env _ a, .Env _ b => a = b
  | _, _ => False

theorem frames_refl (xs : List stack) : LIST_REL Frame xs xs := by
  induction xs with
  | nil => trivial
  | cons a xs ih => exact ⟨by cases a <;> simp [Frame], ih⟩

theorem frame_transfer (f : stack → stack → Prop)
    (e : ∀ a b, f a b = Frame a b) : f = Frame := funext fun a => funext (e a)

theorem frames_len {xs ys : List stack} (h : LIST_REL Frame xs ys) : LENGTH xs = LENGTH ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | contradiction
  | cons a xs ih =>
    cases ys with
    | nil => contradiction
    | cons b ys => exact congrArg Nat.succ (ih h.2)

theorem frames_last (n : Nat) {xs ys : List stack} (h : LIST_REL Frame xs ys) :
    LIST_REL Frame (LASTN n xs) (LASTN n ys) := by
  have hdrop : ∀ k (as bs : List stack), LIST_REL Frame as bs →
      LIST_REL Frame (as.drop k) (bs.drop k) := by
    intro k
    induction k with
    | zero => exact fun _ _ h => h
    | succ k ih =>
      intro as bs h
      cases as <;> cases bs <;> first | trivial | contradiction | exact ih _ _ h.2
  unfold LASTN
  rw [List.take_reverse, List.take_reverse, List.reverse_reverse, List.reverse_reverse]
  have l := frames_len h
  unfold LENGTH at l
  rw [l]
  exact hdrop _ _ _ h

inductive Mode (γ : Type) : Type → Type → Type 1
  | compiler {α β : Type} (t : state β γ) : Mode γ α β
  | limit {α : Type} (l : limits) : Mode γ α α
  | sizes {α : Type} : Mode γ α α

def need : Mode γ α β → Prop
  | .compiler _ => True
  | _ => False

def exactSizes : Mode γ α β → Prop
  | .sizes => False
  | _ => True

def SameSize (m : Mode γ α β) {δ : Type} (x y : δ) := exactSizes m → x = y

inductive Rel : {α β : Type} → Mode γ α β → state α γ → state β γ → Prop
  | compiler {α β : Type} (s : state α γ) (t : state β γ) : Rel (.compiler t) s (recode s t)
  | limit {α : Type} (s : state α γ) (l : limits) (mx : Option Nat) (ok : Prop) (pk : Nat) :
      Rel (.limit l) s { s with limits := l, stack_max := mx, safe_for_space := ok, peak_heap_length := pk }
  | sizes {α : Type} (s : state α γ) (ls : Option Nat) (xs : List stack) (mx : Option Nat) (fs : spt Nat)
      (ok : Prop) (pk : Nat) (h : LIST_REL Frame s.stack xs) :
      Rel .sizes s { s with
        locals_size := ls, stack := xs, stack_max := mx, stack_frame_sizes := fs,
        safe_for_space := ok, peak_heap_length := pk }

variable {m : Mode γ α β} {s u : state α γ} {t : state β γ}

theorem Rel.loc (h : Rel m s t) : t.locals = s.locals := by cases h <;> rfl
theorem Rel.clk (h : Rel m s t) : t.clock = s.clock := by cases h <;> rfl
theorem Rel.ref (h : Rel m s t) : t.refs = s.refs := by cases h <;> rfl
theorem Rel.code (h : Rel m s t) : t.code = s.code := by cases h <;> rfl
theorem Rel.sz (h : Rel m s t) : SameSize m s.stack_frame_sizes t.stack_frame_sizes := by
  cases h <;> intro a <;> first | rfl | contradiction

theorem Rel.localEnv (h : Rel m s t) (e : spt v) :
    Rel m { s with locals := e } { t with locals := e } := by
  cases h with
  | compiler => exact .compiler _ _
  | limit => exact .limit _ _ _ _ _
  | sizes _ _ _ _ _ _ _ hr => exact .sizes _ _ _ _ _ _ _ hr

theorem Rel.set (h : Rel m s t) (i : Nat) (x : v) : Rel m (set_var i x s) (set_var i x t) := by
  unfold set_var
  rw [h.loc]
  exact h.localEnv _

theorem Rel.setMany (h : Rel m s t) (is : List Nat) (xs : List v) :
    Rel m (set_vars is xs s) (set_vars is xs t) := by
  unfold set_vars
  rw [h.loc]
  exact h.localEnv _

theorem Rel.dec (h : Rel m s t) : Rel m (dec_clock s) (dec_clock t) := by
  cases h with
  | compiler => exact .compiler _ _
  | limit => exact .limit _ _ _ _ _
  | sizes _ _ _ _ _ _ _ hr => exact .sizes _ _ _ _ _ _ _ hr

theorem Rel.clear (h : Rel m s t) :
    Rel m { s with locals := LN, stack := [] } { t with locals := LN, stack := [] } := by
  cases h with
  | compiler => exact .compiler _ _
  | limit => exact .limit _ _ _ _ _
  | sizes => exact .sizes _ _ _ _ _ _ _ (frames_refl [])

theorem Rel.flush (h : Rel m s t) (b : Prop) : Rel m (flush_state b s) (flush_state b t) := by
  unfold flush_state
  split <;> cases h
  all_goals first | exact .compiler _ _ | exact .limit _ _ _ _ _ |
    exact .sizes _ _ _ _ _ _ _ (frames_refl []) | exact .sizes _ _ _ _ _ _ _ (by assumption)

theorem Rel.space (h : Rel m s t) (n : Nat) : Rel m (add_space s n) (add_space t n) := by
  cases h with
  | compiler => exact .compiler _ _
  | limit => exact .limit _ _ _ _ _
  | sizes _ _ _ _ _ _ _ hr => exact .sizes _ _ _ _ _ _ _ hr


theorem Rel.push (h : Rel m s t) (e : spt v) (b : Prop) :
    Rel m (push_env e b s) (push_env e b t) := by
  unfold push_env
  split <;> cases h
  all_goals try first | exact .compiler _ _ | exact .limit _ _ _ _ _
  · rename_i hr
    dsimp only
    rw [← frames_len hr]
    exact .sizes _ _ _ _ _ _ _ ⟨⟨rfl,rfl⟩,hr⟩
  · rename_i hr
    exact .sizes _ _ _ _ _ _ _ ⟨rfl,hr⟩

theorem Rel.call (h : Rel m s t) (args : List v) {a b : Option Nat} (sz : SameSize m a b) :
    Rel m (call_env args a s) (call_env args b t) := by
  cases h with
  | compiler => rw [sz trivial]; exact .compiler _ _
  | limit => rw [sz trivial]; exact .limit _ _ _ _ _
  | sizes _ _ _ _ _ _ _ hr => exact .sizes _ _ _ _ _ _ _ hr

inductive Linked {A B : Type} (R : A → B → Prop) : Option A → Option B → Prop
  | nil : Linked R none none
  | pair {a b} : R a b → Linked R (some a) (some b)

theorem Rel.cut (h : Rel m s t) (ns : Option (spt _root_.Unit)) :
    Linked (Rel m) (cut_state_opt ns s) (cut_state_opt ns t) := by
  unfold cut_state_opt cut_state
  rw [h.loc]
  (repeat' split) <;> first | exact .nil | exact .pair h | exact .pair (h.localEnv _)

theorem Rel.pop (h : Rel m s t) : Linked (Rel m) (pop_env s) (pop_env t) := by
  unfold pop_env
  cases h with
  | compiler | limit =>
    dsimp only [recode]
    (repeat' split) <;> first | exact .nil | exact .pair (.compiler _ _) | exact .pair (.limit _ _ _ _ _)
  | sizes s ls xs mx fs ok pk hr =>
    dsimp only
    cases ha : s.stack with
    | nil => rw [ha] at hr; cases xs <;> first | exact .nil | contradiction
    | cons a as =>
      rw [ha] at hr
      cases xs with
      | nil => contradiction
      | cons b bs =>
        obtain ⟨f, g⟩ := hr
        cases a <;> cases b <;> simp [Frame] at f
        · subst_vars; exact .pair (.sizes _ _ _ _ _ _ _ g)
        · obtain ⟨rfl,rfl⟩ := f; exact .pair (.sizes _ _ _ _ _ _ _ g)

theorem Rel.jump (h : Rel m s t) : Linked (Rel m) (jump_exc s) (jump_exc t) := by
  unfold jump_exc
  cases h with
  | compiler | limit =>
    dsimp only [recode]
    (repeat' split) <;> first | exact .nil | exact .pair (.compiler _ _) | exact .pair (.limit _ _ _ _ _)
  | sizes s ls xs mx fs ok pk hr =>
    dsimp only
    rw [← frames_len hr]
    split
    · have f := frames_last (s.handler + 1) hr
      generalize LASTN (s.handler + 1) s.stack = as at *
      generalize LASTN (s.handler + 1) xs = bs at *
      cases as <;> cases bs <;> try first | exact .nil | contradiction
      obtain ⟨a, g⟩ := f
      rename_i x xs y ys
      cases x <;> cases y <;> simp [Frame] at a
      · exact .nil
      · obtain ⟨rfl,rfl⟩ := a; exact .pair (.sizes _ _ _ _ _ _ _ g)
    · exact .nil

end Aux.M17PartR
