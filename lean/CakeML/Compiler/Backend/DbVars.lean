import CakeML.Prelude.Sptree
import CakeML.Aux.M10PartD.SptKeys

open Classical
noncomputable section
namespace db_vars
open HOL 
set_option maxHeartbeats 4000000

/- HOL4: Datatype:
  db_var_set = Empty
             | Var num
             | Shift num db_var_set
             | Union db_var_set db_var_set -/
inductive db_var_set where
  | Empty
  | Var : Nat → db_var_set
  | Shift : Nat → db_var_set → db_var_set
  | Union : db_var_set → db_var_set → db_var_set
  deriving Inhabited
export db_var_set (Empty Var Shift Union)
/- HOL4: Datatype:
  db_var_set = Empty
             | Var num
             | Shift num db_var_set
             | Union db_var_set db_var_set -/
def db_var_set_size : db_var_set → Nat
  | .Empty => 0
  | .Var n => 1+n
  | .Shift n d => 1+n+db_var_set_size d
  | .Union a b => 1+db_var_set_size a+db_var_set_size b
/- HOL4: Datatype:
  db_var_set = Empty
             | Var num
             | Shift num db_var_set
             | Union db_var_set db_var_set -/
def db_var_set_CASE {α : Type} (d : db_var_set) (e : α) (v : Nat → α)
    (s : Nat → db_var_set → α) (u : db_var_set → db_var_set → α) : α :=
  match d with
  | .Empty => e
  | .Var n => v n
  | .Shift n x => s n x
  | .Union x y => u x y
/- HOL4: Definition mk_Union_def:
  mk_Union t1 t2 =
    if t1 = Empty then t2 else
    if t2 = Empty then t1 else
      Union t1 t2 -/
def mk_Union (a b : db_var_set) := if a = Empty then b else if b = Empty then a else Union a b
/- HOL4: Definition list_mk_Union_def:
  (list_mk_Union [] = Empty) /\
  (list_mk_Union (x::xs) = mk_Union x (list_mk_Union xs)) -/
def list_mk_Union : List db_var_set → db_var_set
  | [] => Empty
  | x::xs => mk_Union x (list_mk_Union xs)
/- HOL4: Definition db_to_set_acc_def:
  (db_to_set_acc (n:num) (Empty:db_var_set) s = s) /\
  (db_to_set_acc n (Var v) s =
     if v < n then s else insert (v - n) () s) /\
  (db_to_set_acc n (Shift k d) s = db_to_set_acc (n+k) d s) /\
  (db_to_set_acc n (Union v1 v2) s =
     db_to_set_acc n v1 (db_to_set_acc n v2 s)) -/
def db_to_set_acc (n : Nat) : db_var_set → num_set → num_set
  | .Empty, s => s
  | .Var v, s => if v < n then s else sptree.insert (v-n) () s
  | .Shift k d, s => db_to_set_acc (n+k) d s
  | .Union a b, s => db_to_set_acc n a (db_to_set_acc n b s)
/- HOL4: Definition db_to_set_def:
  db_to_set db = db_to_set_acc 0 db LN -/
def db_to_set (d : db_var_set) := db_to_set_acc 0 d LN
/- HOL4: Definition vars_to_list_def:
  vars_to_list db = MAP FST (toAList (db_to_set db)) -/
def vars_to_list (d : db_var_set) := (sptree.toAList (db_to_set d)).map Prod.fst
/- HOL4: Definition vars_from_list_def:
  vars_from_list vs = FOLDL (\s1 v. Union (Var v) s1) Empty vs -/
def vars_from_list (vs : List Nat) := vs.foldl (fun s v => Union (Var v) s) Empty
/- HOL4: Definition vars_flatten_def:
  vars_flatten db = vars_from_list (vars_to_list db) -/
def vars_flatten (d : db_var_set) := vars_from_list (vars_to_list d)
/- HOL4: Definition has_var_def[simp]:
  (has_var n Empty <=> F) /\
  (has_var n (Var v) <=> (n = v)) /\
  (has_var n (Shift k d) <=> has_var (n + k) d) /\
  (has_var n (Union d1 d2) <=> has_var n d1 \/ has_var n d2) -/
def has_var (n : Nat) : db_var_set → Prop
  | .Empty => False
  | .Var v => n = v
  | .Shift k d => has_var (n+k) d
  | .Union a b => has_var n a ∨ has_var n b

/- HOL4: mk_Union Empty A = A ∧ mk_Union A Empty = A -/
theorem mk_Union_Empty (A : db_var_set) :
    mk_Union Empty A = A ∧ mk_Union A Empty = A := by
  by_cases h : A = Empty <;> simp [mk_Union, h]

/- HOL4: FOLDR (λ(x,l) (ts,frees). (x::ts, mk_Union l frees)) ([], A) l =
   let (ts, fvs) = UNZIP l in
     (ts, list_mk_Union (fvs ++ [A])) -/
theorem FOLDR_mk_Union_UNZIP {α : Type} (A : db_var_set) (l : List (α × db_var_set)) :
    FOLDR (fun (x,d) (ts,frees) => (x::ts,mk_Union d frees)) ([],A) l =
      (let (ts,fvs) := UNZIP l
       (ts,list_mk_Union (fvs ++ [A]))) := by
  induction l with
  | nil => simp [FOLDR, UNZIP, list_mk_Union, mk_Union]
  | cons p ps ih =>
    rcases p with ⟨x,d⟩
    simpa [FOLDR, UNZIP, list_mk_Union] using congrArg (fun p : List α × db_var_set => (x::p.1,mk_Union d p.2)) ih

/- HOL4: ∀s n a. wf a ⇒ wf (db_to_set_acc n s a) -/
theorem wf_db_to_set_acc :
    ∀s n a, sptree.wf a → sptree.wf (db_to_set_acc n s a) := by
  have ins_ne : ∀ k (a : num_set), sptree.insert k () a ≠ LN := by
    intro k a
    cases a <;> rw [sptree.insert] <;> split <;> simp_all <;>
      split <;> simp
  have ins_wf : ∀ k (a : num_set), sptree.wf a → sptree.wf (sptree.insert k () a) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro a ha
      have hk : k ≠ 0 → (k-1)/2 < k := by omega
      cases a <;> rw [sptree.insert] <;> split
      all_goals try simpa [sptree.wf] using ha
      all_goals try simp [sptree.wf]
      all_goals split
      all_goals simp_all [sptree.wf, ih, ins_ne]
  intro s
  induction s with
  | Empty => simp [db_to_set_acc]
  | Var v =>
    intro n a ha
    simp only [db_to_set_acc]
    split
    · exact ha
    · exact ins_wf _ _ ha
  | Shift k d ih => intro n a ha; exact ih (n+k) a ha
  | Union a b iha ihb => intro n s hs; exact iha n _ (ihb n s hs)

/- HOL4: ∀db. wf (db_to_set db) -/
theorem wf_db_to_set :
    ∀db, sptree.wf (db_to_set db) := by
  intro db
  exact wf_db_to_set_acc db 0 LN trivial

/- HOL4: has_var n (mk_Union l1 l2) <=> has_var n l1 \/ has_var n l2 -/
theorem has_var_mk_Union (n : Nat) (l1 l2 : db_var_set) :
    has_var n (mk_Union l1 l2) ↔ has_var n l1 ∨ has_var n l2 := by
  by_cases h : l1 = Empty
  · subst l1
    simp [mk_Union, has_var]
  · by_cases k : l2 = Empty
    · subst l2
      simp [mk_Union, has_var, h]
    · simp [mk_Union, h, k, has_var]

/- HOL4: !ls. has_var n (list_mk_Union ls) <=> EXISTS (has_var n) ls -/
theorem has_var_list_mk_Union (n : Nat) :
    ∀ls, has_var n (list_mk_Union ls) ↔ EXISTS (has_var n) ls := by
  intro ls
  induction ls with
  | nil => rfl
  | cons x xs ih => simp [list_mk_Union, has_var_mk_Union, EXISTS, ih]

/- HOL4: !d n k s.
     lookup n (db_to_set_acc k d s) =
       if has_var (n + k) d then SOME () else lookup n s -/
theorem lookup_db_to_set_acc :
    ∀d n k s, sptree.lookup n (db_to_set_acc k d s) = if has_var (n + k) d then some () else sptree.lookup n s := by
  have ins : ∀ k n (s : num_set), sptree.lookup n (sptree.insert k () s) =
      if n = k then some () else sptree.lookup n s := by
    have ev : ∀ n, EVEN n ↔ n % 2 = 0 := by
      intro n
      induction n with
      | zero => simp [EVEN]
      | succ n ih => rw [EVEN, ih]; omega
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro n s
      by_cases hk : k = 0
      · subst k
        by_cases hn : n = 0 <;> cases s <;> rw [sptree.insert] <;> simp [sptree.lookup, hn]
      · have hd : (k-1)/2 < k := by omega
        have hrec := ih _ hd
        have ar : ∀ n, n ≠ 0 → (EVEN n ↔ EVEN k) →
            ((n-1)/2 = (k-1)/2 ↔ n = k) := by
          intro n hn he
          simp only [ev] at he
          omega
        cases s <;> rw [sptree.insert] <;> simp only [hk, ↓reduceIte]
        all_goals split <;> rename_i he
        all_goals rw [sptree.lookup]
        all_goals by_cases hn : n = 0
        all_goals try simp [hn, hk, Ne.symm hk, sptree.lookup]
        all_goals try simp only [hn, ↓reduceIte]
        all_goals by_cases hne : EVEN n
        all_goals simp only [hne, ↓reduceIte]
        all_goals try rw [hrec]
        all_goals try simp only [sptree.lookup]
        all_goals
          try
            have neq : n ≠ k := by
              intro h
              subst n
              contradiction
            simp_all
        all_goals
          have eqs : ((n-1)/2 = (k-1)/2 ↔ n = k) := by
            apply ar n hn
            simp_all
          simp_all [eqs]
  intro d
  induction d with
  | Empty => simp [db_to_set_acc, has_var]
  | Var v =>
    intro n k s
    rw [db_to_set_acc]
    by_cases h : v < k
    · have hn : n+k ≠ v := by omega
      simp [h, has_var, hn]
    · have hn : n = v-k ↔ n+k = v := by omega
      simp [h, ins, has_var, hn]
  | Shift j d ih =>
    intro n k s
    simpa [db_to_set_acc, has_var, Nat.add_assoc] using ih n (k+j) s
  | Union a b iha ihb =>
    intro n k s
    simp only [db_to_set_acc, iha, ihb, has_var]
    by_cases ha : has_var (n+k) a <;> by_cases hb : has_var (n+k) b <;> simp [ha, hb]

/- HOL4: has_var n d = (lookup n (db_to_set d) = SOME ()) -/
theorem lookup_db_to_set (n : Nat) (d : db_var_set) :
    has_var n d ↔ sptree.lookup n (db_to_set d) = some () := by
  simp only [db_to_set, lookup_db_to_set_acc, Nat.add_zero, sptree.lookup]
  by_cases h : has_var n d <;> simp [h]

/- HOL4: lookup n (db_to_set (Shift k s)) = lookup (n+k) (db_to_set s) -/
theorem lookup_db_to_set_Shift (n k : Nat) (s : db_var_set) :
    sptree.lookup n (db_to_set (Shift k s)) = sptree.lookup (n + k) (db_to_set s) := by
  simp [db_to_set, lookup_db_to_set_acc, has_var, sptree.lookup]

/- HOL4: MEM n (vars_to_list d) = has_var n d -/
theorem MEM_vars_to_list (n : Nat) (d : db_var_set) :
    MEM n (vars_to_list d) ↔ has_var n d := by
  change n ∈ _root_.Aux.M10PartD.sptKeys (db_to_set d) ↔ _
  rw [_root_.Aux.M10PartD.mem_sptKeys]
  constructor
  · rintro ⟨a,ha⟩
    cases a
    exact (lookup_db_to_set n d).mpr ha
  · intro h
    exact ⟨(),(lookup_db_to_set n d).mp h⟩

/- HOL4: !vs n s. has_var n (FOLDL (\s1 v. Union (Var v) s1) s vs) <=>
             MEM n vs \/ has_var n s -/
theorem has_var_FOLDL_Union :
    ∀ vs n s, has_var n (FOLDL (fun s1 v => Union (Var v) s1) s vs) ↔ MEM n vs ∨ has_var n s := by
  intro vs
  induction vs with
  | nil => simp [FOLDL]
  | cons x xs ih =>
    intro n s
    simp [FOLDL, ih, has_var, MEM, or_comm, or_left_comm, or_assoc]

/- HOL4: !vs n. has_var n (vars_from_list vs) <=> MEM n vs -/
theorem MEM_vars_from_list :
    ∀vs n, has_var n (vars_from_list vs) ↔ MEM n vs := by
  intro vs n
  simpa [vars_from_list, has_var] using has_var_FOLDL_Union vs n Empty

/- HOL4: has_var n (vars_flatten d) = has_var n d -/
theorem has_var_vars_flatten (n : Nat) (d : db_var_set) :
    has_var n (vars_flatten d) ↔ has_var n d := by
  rw [vars_flatten, MEM_vars_from_list, MEM_vars_to_list]

/- HOL4: ALL_DISTINCT (vars_to_list d) -/
theorem ALL_DISTINCT_vars_to_list (d : db_var_set) :
    ALL_DISTINCT (vars_to_list d) := by
  have h := _root_.Aux.M10PartD.nodup_sptKeys (db_to_set d)
  have all : ∀ xs : List Nat, xs.Nodup → ALL_DISTINCT xs := by
    intro xs
    induction xs with
    | nil => intro _; trivial
    | cons x xs ih =>
      intro h
      exact ⟨(List.nodup_cons.mp h).1,ih (List.nodup_cons.mp h).2⟩
  exact all _ h

end db_vars
