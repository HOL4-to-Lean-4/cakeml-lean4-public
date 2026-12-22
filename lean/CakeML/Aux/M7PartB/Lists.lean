import CakeML.Aux.M7PartB.Eval
import CakeML.Basis.ListProg

noncomputable section
open Classical HOL mlstring ast «namespace» semanticPrimitives ml_prog
open ml_translator hiding Eq And
namespace Aux.M7PartB
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem inModule {m : mlstring} {x : «namespace» mlstring mlstring v}
    {vs ms id w} (h : nsLookup x id = some w) :
    nsLookup (Bind vs ((m,x)::ms)) (Long m id) = some w := by
  simp [nsLookup, ALOOKUP, h]

theorem nextModule {m n : mlstring} {x : «namespace» mlstring mlstring v}
    {vs ms id w} (ne : n ≠ m) (h : nsLookup (Bind vs ms) (Long n id) = some w) :
    nsLookup (Bind vs ((m,x)::ms)) (Long n id) = some w := by
  simpa [nsLookup, ALOOKUP, ne, Ne.symm ne] using h

variable {α β : Type} (a : α → v → Prop)

theorem tlArrow : Arrow (LIST_TYPE a) (LIST_TYPE a) TL ListProg.tl_v := by
  apply closure
  intro xs w hw
  cases xs with
  | nil =>
    rw [LIST_TYPE] at hw
    subst w
    refine nilCase ?_ ?_ ?_ (nilList a ?_)
    all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
  | cons x xs =>
    obtain ⟨u,z,rfl,hu,hz⟩ := hw
    refine consCase (x := u) (xs := z) ?_ ?_ (by apply litNe; decide) ?_ (readVar hz ?_)
    all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)

theorem revAcc (xs : List α) :
    Arrow (ml_translator.Eq (LIST_TYPE a) xs) (Arrow (LIST_TYPE a) (LIST_TYPE a))
      (fun l acc => REVERSE l ++ acc) ListProg.rev_v := by
  induction xs with
  | nil =>
    intro l
    apply recAt
    rintro w ⟨rfl,hw⟩
    rw [LIST_TYPE] at hw
    subst w
    apply Eval_Fun
    intro u acc hu
    refine nilCase ?_ ?_ ?_ (readVar hu ?_)
    all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
  | cons x xs ih =>
    intro l
    apply recAt
    rintro w ⟨rfl,hw⟩
    obtain ⟨u,z,rfl,hu,hz⟩ := hw
    apply Eval_Fun
    intro t acc ht
    simp only [REVERSE,List.reverse_cons,List.append_assoc,List.singleton_append]
    refine consCase (x := u) (xs := z) ?_ ?_ (by apply litNe; decide) ?_
      (Eval_Arrow _ _ _ _ _ _ (x :: acc)
        (Eval_Arrow _ _ (fun l acc => REVERSE l ++ acc) _ _ _ xs (readVar ih ?_)
          (Eval_Eq _ _ _ xs (readVar hz ?_)))
        (consList (readVar hu ?_) (readVar ht ?_) ?_))
    all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)

theorem revArrow : Arrow (LIST_TYPE a) (LIST_TYPE a) REVERSE ListProg.reverse_v := by
  apply closure
  intro xs w hw
  rw [← List.append_nil (REVERSE xs)]
  refine Eval_Arrow _ _ _ _ _ _ []
    (Eval_Arrow _ _ (fun l acc => REVERSE l ++ acc) _ _ _ xs (readVar (revAcc a xs) ?_)
      (Eval_Eq _ _ _ xs (readVar hw ?_))) (nilList a ?_)
  all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)

theorem con5 {env : sem_env v} {Q : v → Prop} {id : «namespace».id modN conN} {t : stamp}
    {p1 : v → Prop} {e1 : exp} (h1 : Eval env e1 p1)
    {p2 : v → Prop} {e2 : exp} (h2 : Eval env e2 p2)
    {p3 : v → Prop} {e3 : exp} (h3 : Eval env e3 p3)
    {p4 : v → Prop} {e4 : exp} (h4 : Eval env e4 p4)
    {p5 : v → Prop} {e5 : exp} (h5 : Eval env e5 p5)
    (l : nsLookup env.c id = some (5, t))
    (g : ∀ u w x y z, p1 u → p2 w → p3 x → p4 y → p5 z → Q (Conv (some t) [u,w,x,y,z])) :
    Eval env (Con (some id) [e1,e2,e3,e4,e5]) Q := by
  refine Eval_Con env Q id [(p1,e1),(p2,e2),(p3,e3),(p4,e4),(p5,e5)] t ⟨l, ?_, ?_⟩
  · simp [EVERY,h1,h2,h3,h4,h5]
  intro vs h
  rcases vs with _ | ⟨u, _ | ⟨w, _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | rest⟩⟩⟩⟩⟩ <;> simp [LIST_REL] at h
  exact g _ _ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

theorem lengthAcc (xs : List α) :
    Arrow (ml_translator.Eq (LIST_TYPE a) xs) (Arrow NUM NUM)
      (fun l acc => LENGTH l + acc) ListProg.length_aux_v := by
  induction xs with
  | nil =>
    intro l
    apply recAt
    rintro w ⟨rfl,hw⟩
    rw [LIST_TYPE] at hw
    subst w
    apply Eval_Fun
    intro u acc hu
    simp only [LENGTH,List.length_nil,Nat.zero_add]
    refine nilCase ?_ ?_ ?_ (readVar hu ?_)
    all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
  | cons x xs ih =>
    intro l
    apply recAt
    rintro w ⟨rfl,hw⟩
    obtain ⟨u,z,rfl,hu,hz⟩ := hw
    apply Eval_Fun
    intro t acc ht
    change Eval _ _ (NUM (LENGTH (x::xs) + acc))
    rw [show LENGTH (x::xs) + acc = LENGTH xs + (acc+1) by simp [LENGTH] <;> omega]
    refine consCase (x := u) (xs := z) ?_ ?_ (by apply litNe; decide) ?_
      (Eval_Arrow _ _ _ _ _ _ (acc+1)
        (Eval_Arrow _ _ (fun l acc => LENGTH l + acc) _ _ _ xs (readVar ih ?_)
          (Eval_Eq _ _ _ xs (readVar hz ?_)))
        (Eval_NUM_ADD _ _ _ acc 1 (readVar ht ?_) (Eval_Val_NUM _ 1)))
    all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)

theorem lengthArrow : Arrow (LIST_TYPE a) NUM LENGTH ListProg.length_v := by
  apply closure
  intro xs w hw
  refine Eval_Arrow _ _ _ _ _ _ 0
    (Eval_Arrow _ _ (fun l acc => LENGTH l + acc) _ _ _ xs (readVar (lengthAcc a xs) ?_)
      (Eval_Eq _ _ _ xs (readVar hw ?_))) (Eval_Val_NUM _ 0)
  all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)

theorem mapAt (b : β → v → Prop) (xs : List α) :
    Arrow (Arrow a b) (Arrow (ml_translator.Eq (LIST_TYPE a) xs) (LIST_TYPE b))
      MAP ListProg.map_1_v := by
  induction xs with
  | nil =>
    intro f
    apply recAt
    intro u hu
    apply Eval_Fun
    rintro w l ⟨rfl,hw⟩
    rw [LIST_TYPE] at hw
    subst w
    refine nilCase ?_ ?_ ?_ (nilList b ?_)
    all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)
  | cons x xs ih =>
    intro f
    apply recAt
    intro t ht
    apply Eval_Fun
    rintro w l ⟨rfl,hw⟩
    obtain ⟨u,z,rfl,hu,hz⟩ := hw
    refine consCase (x := u) (xs := z) ?_ ?_ (by apply litNe; decide) ?_
      (Eval_Let b (LIST_TYPE b) (fun y => y :: MAP f xs) _ _ _ _ (f x)
        ⟨Eval_Arrow _ _ f _ _ _ x (readVar ht ?_) (readVar hu ?_), ?_⟩)
    all_goals try (solve | repeat (first | apply hit | apply skip; · apply litNe; decide))
    intro y hy
    refine consList (readVar hy ?_)
      (Eval_Arrow _ _ _ _ _ _ xs (Eval_Arrow _ _ MAP _ _ _ f (readVar ih ?_) (readVar ht ?_))
        (Eval_Eq _ _ _ xs (readVar hz ?_))) ?_
    all_goals repeat (first | apply hit | apply skip; · apply litNe; decide)

end Aux.M7PartB
