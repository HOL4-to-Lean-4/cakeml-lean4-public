import CakeML.Aux.M17PartW.Install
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
open closLang (IntOp WordOp WordTest)
open ast (Compare W8)
set_option maxHeartbeats 1500000

def testResult (s : B α β) (opt : Option W) : semanticPrimitives.result (W × B α β) bviSem.exn_or_ret :=
  match opt with
  | none => Rerr (Rabort Rtype_error)
  | some v => Rval (v,s)

theorem bviTest (op : closLang.op) (f : List W → Option W)
    (aux : ∀ vs, bviSem.do_app_aux op vs s = some none)
    (lower : ∀ vs, bvlSem.do_app op vs (bviSem.bvi_to_bvl s) =
      match f vs with
      | some v => Rval (v,bviSem.bvi_to_bvl s)
      | none => bvlSem.Error)
    (ne : op ≠ .Install) (vs : List W) :
    bviSem.do_app op vs s = testResult s (f vs) := by
  rw [bviSem.do_app,if_neg ne,aux]
  simp only [lower]
  cases f vs <;> rfl

theorem revPair (f g : List W → Option W)
    (hf : ∀ xs, xs.length ≠ 2 → f xs = none)
    (hg : ∀ xs, xs.length ≠ 2 → g xs = none)
    (h : ∀ x y, f [x,y] = g [y,x]) (xs : List W) : f xs = g xs.reverse := by
  by_cases e : xs.length = 2
  · rcases xs with _|⟨x,_|⟨y,_|⟨z,zs⟩⟩⟩ <;> simp at e
    exact h x y
  rw [hf _ e,hg _ (by simpa using e)]

theorem gtSwap (vs : List W) (s : B α β) :
    bviSem.do_app (IntOp .Greater) vs s =
      bviSem.do_app (IntOp .Less) vs.reverse s := by
  rw [bviTest _ (bvlSem.do_int_app .Greater) (fun _ => rfl) (fun _ => rfl) (by simp),
      bviTest (IntOp .Less) (bvlSem.do_int_app .Less) (fun _ => rfl) (fun _ => rfl) (by simp)]
  congr 1
  apply revPair
  · intro xs h
    rcases xs with _|⟨a,_|⟨b,_|⟨c,cs⟩⟩⟩ <;> try rfl
    all_goals try exact (h rfl).elim
    all_goals cases a <;> first | rfl | (cases b <;> rfl)
  · intro xs h
    rcases xs with _|⟨a,_|⟨b,_|⟨c,cs⟩⟩⟩ <;> try rfl
    all_goals try exact (h rfl).elim
    all_goals cases a <;> first | rfl | (cases b <;> rfl)
  · intro x y
    cases x <;> cases y <;> try rfl

theorem geSwap (vs : List W) (s : B α β) :
    bviSem.do_app (IntOp .GreaterEq) vs s =
      bviSem.do_app (IntOp .LessEq) vs.reverse s := by
  rw [bviTest _ (bvlSem.do_int_app .GreaterEq) (fun _ => rfl) (fun _ => rfl) (by simp),
      bviTest (IntOp .LessEq) (bvlSem.do_int_app .LessEq) (fun _ => rfl) (fun _ => rfl) (by simp)]
  congr 1
  apply revPair
  · intro xs h
    rcases xs with _|⟨a,_|⟨b,_|⟨c,cs⟩⟩⟩ <;> try rfl
    all_goals try exact (h rfl).elim
    all_goals cases a <;> first | rfl | (cases b <;> rfl)
  · intro xs h
    rcases xs with _|⟨a,_|⟨b,_|⟨c,cs⟩⟩⟩ <;> try rfl
    all_goals try exact (h rfl).elim
    all_goals cases a <;> first | rfl | (cases b <;> rfl)
  · intro x y
    cases x <;> cases y <;> try rfl

theorem wgtSwap (vs : List W) (s : B α β) :
    bviSem.do_app (WordOp (WordTest W8 (Compare .Gt))) vs s =
      bviSem.do_app (WordOp (WordTest W8 (Compare .Lt))) vs.reverse s := by
  rw [bviTest _ (bvlSem.do_word_app (WordTest W8 (Compare .Gt))) (fun _ => rfl) (fun _ => rfl) (by simp),
      bviTest (WordOp (WordTest W8 (Compare .Lt))) (bvlSem.do_word_app (WordTest W8 (Compare .Lt))) (fun _ => rfl) (fun _ => rfl) (by simp)]
  congr 1
  apply revPair
  · intro xs h
    rcases xs with _|⟨a,_|⟨b,_|⟨c,cs⟩⟩⟩ <;> try rfl
    all_goals try exact (h rfl).elim
    all_goals cases a <;> first | rfl | (cases b <;> rfl)
  · intro xs h
    rcases xs with _|⟨a,_|⟨b,_|⟨c,cs⟩⟩⟩ <;> try rfl
    all_goals try exact (h rfl).elim
    all_goals cases a <;> first | rfl | (cases b <;> rfl)
  · intro x y
    cases x <;> cases y <;> try rfl
    simp only [bvlSem.do_word_app,semanticPrimitives.int_cmp]
    split <;> split <;> first | rfl | omega | grind

theorem wgeSwap (vs : List W) (s : B α β) :
    bviSem.do_app (WordOp (WordTest W8 (Compare .Geq))) vs s =
      bviSem.do_app (WordOp (WordTest W8 (Compare .Leq))) vs.reverse s := by
  rw [bviTest _ (bvlSem.do_word_app (WordTest W8 (Compare .Geq))) (fun _ => rfl) (fun _ => rfl) (by simp),
      bviTest (WordOp (WordTest W8 (Compare .Leq))) (bvlSem.do_word_app (WordTest W8 (Compare .Leq))) (fun _ => rfl) (fun _ => rfl) (by simp)]
  congr 1
  apply revPair
  · intro xs h
    rcases xs with _|⟨a,_|⟨b,_|⟨c,cs⟩⟩⟩ <;> try rfl
    all_goals try exact (h rfl).elim
    all_goals cases a <;> first | rfl | (cases b <;> rfl)
  · intro xs h
    rcases xs with _|⟨a,_|⟨b,_|⟨c,cs⟩⟩⟩ <;> try rfl
    all_goals try exact (h rfl).elim
    all_goals cases a <;> first | rfl | (cases b <;> rfl)
  · intro x y
    cases x <;> cases y <;> try rfl
    simp only [bvlSem.do_word_app,semanticPrimitives.int_cmp]
    split <;> split <;> first | rfl | omega | grind

end Aux.M17PartW
