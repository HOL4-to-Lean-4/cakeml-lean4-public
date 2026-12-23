import CakeML.Prelude.Cv
noncomputable section
open Classical
namespace HOL
variable {α : Type}
/- HOL4: cv_std$genlist
  genlist i f 0 = [] /\
  genlist i f (SUC n) = f i :: genlist (i+1:num) f n -/
def genlist (i : Nat) (f : Nat → α) : Nat → List α
  | 0 => []
  | n + 1 => f i :: genlist (i + 1) f n

/- HOL4: cv_std$from_fmap -/
def from_fmap [Nonempty α] (f : α → cv) (m : fmap Nat α) :=
  from_sptree_sptree_spt f (sptree.fromAList (fmap_to_alist m))
/- HOL4: cv_std$to_sptree_spt -/
def to_sptree_spt (t : cv → α) : cv → spt α
  | .Pair (.Num 3) (.Pair l (.Pair a r)) => .BS (to_sptree_spt t l) (t a) (to_sptree_spt t r)
  | .Pair (.Num 2) (.Pair l r) => .BN (to_sptree_spt t l) (to_sptree_spt t r)
  | .Num 0 => .LN
  | v => .LS (t (cv_snd v))
/- HOL4: cv_std$to_fmap -/
def to_fmap (f : cv → α) (m : cv) := alist_to_fmap (sptree.toAList (to_sptree_spt f m))
/- HOL4: cv_std$cv_map_fst -/
def cv_map_fst : cv → cv
  | .Pair x y => .Pair (cv_fst x) (cv_map_fst y)
  | _ => .Num 0
/- HOL4: cv_std$cv_map_snd -/
def cv_map_snd : cv → cv
  | .Pair x y => .Pair (cv_snd x) (cv_map_snd y)
  | _ => .Num 0
/- HOL4: cv_std$cv_list_mem -/
def cv_list_mem (x : cv) : cv → cv
  | .Pair y ys => cv_if (cv_eq x y) (.Num 1) (cv_list_mem x ys)
  | _ => .Num 0
/- HOL4: cv_std$cv_replicate_acc, generated from
  replicate_acc n x acc =
    if n = 0:num then acc else replicate_acc (n-1) x (x::acc) -/
def cv_replicate_acc : cv → cv → cv → cv
  | .Num 0, _, acc => acc
  | .Num (n + 1), x, acc => cv_replicate_acc (.Num n) x (.Pair x acc)
  | .Pair _ _, _, acc => acc
termination_by n _ _ => cv_size n
decreasing_by all_goals simp [cv_size] <;> omega

/- HOL4: cv_std$cv_REPLICATE, generated from REPLICATE n c = replicate_acc n c [] -/
def cv_REPLICATE (n x : cv) := cv_replicate_acc n x (.Num 0)
/- HOL4: cv_std$cv_NULL -/
def cv_NULL (x : cv) := cv_if (cv_ispair x) (.Num 0) (.Num 1)
/- HOL4: cv_std$cv_ALOOKUP -/
def cv_ALOOKUP : cv → cv → cv
  | .Pair (.Pair k v) xs, x => if k = x then .Pair (.Num 1) v else cv_ALOOKUP xs x
  | _, _ => .Num 0
/- HOL4: cv_std$cv_ZIP, generated from list$ZIP_def -/
def cv_ZIP : cv → cv
  | .Pair (.Pair x xs) (.Pair y ys) => .Pair (.Pair x y) (cv_ZIP (.Pair xs ys))
  | _ => .Num 0
termination_by v => sizeOf v
decreasing_by simp <;> omega

/- HOL4: cv_std$cv_REV, generated from
  (REV [] acc = acc) /\ (REV (h::t) acc = REV t (h::acc)) -/
def cv_REV : cv → cv → cv
  | .Num _, acc => acc
  | .Pair h t, acc => cv_REV t (.Pair h acc)

/- HOL4: cv_std$cv_REVERSE, generated from !L. REVERSE L = REV L [] -/
def cv_REVERSE (x : cv) := cv_REV x (.Num 0)
end HOL
