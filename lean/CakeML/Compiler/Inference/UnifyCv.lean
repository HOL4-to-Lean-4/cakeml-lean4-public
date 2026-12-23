import CakeML.Compiler.Inference.Unify
import CakeML.Prelude.CvInference
import CakeML.Basis.Pure.BasisCv
import CakeML.Aux.M8PartB.Map
import CakeML.Aux.MCUPartB.CvBasics

noncomputable section
open Classical
namespace unify_cv
open HOL unify infer_t basis_cv


/- HOL4: from_infer_t_infer_t_infer_t (Infer_Tvar_db v0) = cv$Pair (cv$Num 0) (cv$Num v0) ∧
  from_infer_t_infer_t_infer_t (Infer_Tapp v0 v1) =
  cv$Pair (cv$Num 1) (cv$Pair (from_list from_infer_t_infer_t_infer_t v0) (cv$Num v1)) ∧
  from_infer_t_infer_t_infer_t (Infer_Tuvar v0) = cv$Pair (cv$Num 2) (cv$Num v0) -/
mutual
def from_infer_t_infer_t_infer_t : infer_t → cv
  | .Infer_Tvar_db n => .Pair (.Num 0) (.Num n)
  | .Infer_Tapp ts n => .Pair (.Num 1) (.Pair (from_infer_t_infer_t_infer_t___1 ts) (.Num n))
  | .Infer_Tuvar n => .Pair (.Num 2) (.Num n)
def from_infer_t_infer_t_infer_t___1 : List infer_t → cv
  | [] => .Num 0
  | t :: ts => .Pair (from_infer_t_infer_t_infer_t t) (from_infer_t_infer_t_infer_t___1 ts)
end
/- HOL4: ∀x. from_infer_t_infer_t_infer_t___1 x = from_infer_t_infer_t_infer_t_UNION (INR x) -/
def from_infer_t_infer_t_infer_t_UNION := Sum.elim from_infer_t_infer_t_infer_t from_infer_t_infer_t_infer_t___1
/- HOL4: Overload from_infer_t[local] = “from_infer_t_infer_t_infer_t”; -/
abbrev from_infer_t := from_infer_t_infer_t_infer_t

/- HOL4: to_infer_t_infer_t v =
  if cv_has_shape [SOME 1; NONE] v then
    Infer_Tapp (to_list to_infer_t_infer_t (cv_fst (cv_snd v))) (cv$c2n (cv_snd (cv_snd v)))
  else if cv_has_shape [SOME 0] v then Infer_Tvar_db (cv$c2n (cv_snd v))
  else Infer_Tuvar (cv$c2n (cv_snd v)) -/
mutual
def to_infer_t_infer_t : cv → infer_t
  | .Pair (.Num 1) (.Pair ts n) => .Infer_Tapp (to_infer_t_infer_t___1 ts) (c2n n)
  | .Pair (.Num 0) n => .Infer_Tvar_db (c2n n)
  | x => .Infer_Tuvar (c2n (cv_snd x))
def to_infer_t_infer_t___1 : cv → List infer_t
  | .Pair h t => to_infer_t_infer_t h :: to_infer_t_infer_t___1 t
  | .Num _ => []
end
/- HOL4: ∀x. to_infer_t_infer_t___1 x = OUTR (to_infer_t_infer_t_UNION (INR x)) -/
def to_infer_t_infer_t_UNION : cv ⊕ cv → infer_t ⊕ List infer_t :=
  Sum.map to_infer_t_infer_t to_infer_t_infer_t___1

/- HOL4: (∀v0. from_unify_unify_kclkont (DBk v0) = cv$Pair (cv$Num 0) (cv$Num v0)) ∧
  (∀v0 v1.
     from_unify_unify_kclkont (APPk v0 v1) =
     cv$Pair (cv$Num 1) (cv$Pair (from_list from_infer_t_infer_t_infer_t v0) (cv$Num v1))) ∧
  (∀v0. from_unify_unify_kclkont (UVk v0) = cv$Pair (cv$Num 2) (cv$Num v0)) ∧
  ∀v0 v1.
    from_unify_unify_kclkont (CONSk v0 v1) =
    cv$Pair (cv$Num 3) (cv$Pair (from_list from_infer_t_infer_t_infer_t v0) (cv$Num v1)) -/
def from_unify_unify_kclkont : kclkont → cv
  | .DBk n => .Pair (.Num 0) (.Num n)
  | .APPk ts n => .Pair (.Num 1) (.Pair (from_list from_infer_t ts) (.Num n))
  | .UVk n => .Pair (.Num 2) (.Num n)
  | .CONSk ts n => .Pair (.Num 3) (.Pair (from_list from_infer_t ts) (.Num n))
/- HOL4: ∀v. to_unify_kclkont v =
      if cv_has_shape [SOME 0] v then DBk (cv$c2n (cv_snd v))
      else if cv_has_shape [SOME 1; NONE] v then
        APPk (to_list to_infer_t_infer_t (cv_fst (cv_snd v))) (cv$c2n (cv_snd (cv_snd v)))
      else if cv_has_shape [SOME 2] v then UVk (cv$c2n (cv_snd v))
      else CONSk (to_list to_infer_t_infer_t (cv_fst (cv_snd v))) (cv$c2n (cv_snd (cv_snd v))) -/
def to_unify_kclkont (x : cv) : kclkont :=
  let ts := to_list to_infer_t_infer_t (cv_fst (cv_snd x))
  let n := c2n (cv_snd (cv_snd x))
  if cv_has_shape [some 0] x then .DBk (c2n (cv_snd x))
  else if cv_has_shape [some 1, none] x then .APPk ts n
  else if cv_has_shape [some 2] x then .UVk (c2n (cv_snd x))
  else .CONSk ts n

/- HOL4: ∀s n. (∀v. v = lookup n s ⇒ ∀v0. v = SOME v0 ⇒ ∀v0'. v0 = Infer_Tuvar v0' ⇒ tcvwalk_pre s v0') ⇒ tcvwalk_pre s n -/
inductive tcvwalk_pre : spt infer_t → Nat → Prop where
  | intro : (∀ v, v = sptree.lookup n s → ∀ v0, v = some v0 → ∀ v0', v0 = Infer_Tuvar v0' → tcvwalk_pre s v0') → tcvwalk_pre s n
/- HOL4: ∀s it. (∀v0. it = Infer_Tuvar v0 ⇒ tcvwalk_pre s v0) ⇒ tcwalk_pre s it -/
inductive tcwalk_pre : spt infer_t → infer_t → Prop where
  | intro : (∀ v0, it = Infer_Tuvar v0 → tcvwalk_pre s v0) → tcwalk_pre s it
/- HOL4: ∀s n is.
    (∀v0 v1.
       is = v0::v1 ⇒
       (v0 = [] ⇒ tcocwl_pre s n v1) ∧
       ∀v0' v1'.
         v0 = v0'::v1' ⇒
         tcwalk_pre s v0' ∧
         ∀v. v = tcwalk s v0' ⇒
             (∀v0. v = Infer_Tvar_db v0 ⇒ tcocwl_pre s n (v1'::v1)) ∧
             (∀v0 v1''. v = Infer_Tapp v0 v1'' ⇒ tcocwl_pre s n (v0::v1'::v1)) ∧
             ∀v0. v = Infer_Tuvar v0 ⇒ n ≠ v0 ⇒ tcocwl_pre s n (v1'::v1)) ⇒
    tcocwl_pre s n is -/
def tcocwl_pre : spt infer_t → Nat → kcockont → Prop := fun s n xs =>
  ∀ (tcocwl_pre : spt infer_t → Nat → kcockont → Prop),
  (∀ s n xs, (∀ v0 v1, xs = v0::v1 → (v0 = [] → tcocwl_pre s n v1) ∧ ∀ v0' v1', v0 = v0'::v1' → tcwalk_pre s v0' ∧ ∀ v, v = tcwalk s v0' → (∀ v0, v = Infer_Tvar_db v0 → tcocwl_pre s n (v1'::v1)) ∧ (∀ v0 v1'', v = Infer_Tapp v0 v1'' → tcocwl_pre s n (v0::v1'::v1)) ∧ ∀ v0, v = Infer_Tuvar v0 → n ≠ v0 → tcocwl_pre s n (v1'::v1)) → tcocwl_pre s n xs) →
  tcocwl_pre s n xs
/- HOL4: ∀s wl.
    (∀v0 v1.
       wl = v0::v1 ⇒
       ∀v0' v1'.
         v0 = (v0',v1') ⇒
         (v0' = [] ⇒ v1' = [] ⇒ tcunify_pre s v1) ∧
         ∀v0'' v1''.
           v0' = v0''::v1'' ⇒
           ∀v0' v1'³'.
             v1' = v0'::v1'³' ⇒
             tcwalk_pre s v0'' ∧
             ∀v. v = tcwalk s v0'' ⇒
                 (∀v0.
                    v = Infer_Tvar_db v0 ⇒
                    tcwalk_pre s v0' ∧
                    ∀v. v = tcwalk s v0' ⇒
                        (∀v0'. v = Infer_Tvar_db v0' ⇒ v0 = v0' ⇒ tcunify_pre s ((v1'',v1'³')::v1)) ∧
                        ∀v0'. v = Infer_Tuvar v0' ⇒ tcunify_pre (insert v0' (Infer_Tvar_db v0) s) ((v1'',v1'³')::v1)) ∧
                 (∀v0 v1'⁴'.
                    v = Infer_Tapp v0 v1'⁴' ⇒
                    tcwalk_pre s v0' ∧
                    ∀v. v = tcwalk s v0' ⇒
                        (∀v0' v1'⁵'.
                           v = Infer_Tapp v0' v1'⁵' ⇒ v1'⁴' = v1'⁵' ⇒ tcunify_pre s ((v0,v0')::(v1'',v1'³')::v1)) ∧
                        ∀v0'.
                          v = Infer_Tuvar v0' ⇒
                          tcocwl_pre s v0' [v0] ∧
                          (¬tcocwl s v0' [v0] ⇒ tcunify_pre (insert v0' (Infer_Tapp v0 v1'⁴') s) ((v1'',v1'³')::v1))) ∧
                 ∀v0.
                   v = Infer_Tuvar v0 ⇒
                   tcwalk_pre s v0' ∧
                   ∀v. v = tcwalk s v0' ⇒
                       (∀v0'. v = Infer_Tvar_db v0' ⇒ tcunify_pre (insert v0 (Infer_Tvar_db v0') s) ((v1'',v1'³')::v1)) ∧
                       (∀v0' v1'⁴'.
                          v = Infer_Tapp v0' v1'⁴' ⇒
                          tcocwl_pre s v0 [v0'] ∧
                          (¬tcocwl s v0 [v0'] ⇒ tcunify_pre (insert v0 (Infer_Tapp v0' v1'⁴') s) ((v1'',v1'³')::v1))) ∧
                       ∀v0'.
                         v = Infer_Tuvar v0' ⇒
                         (v0 = v0' ⇒ tcunify_pre s ((v1'',v1'³')::v1)) ∧
                         (v0 ≠ v0' ⇒ tcunify_pre (insert v0 (Infer_Tuvar v0') s) ((v1'',v1'³')::v1))) ⇒
    tcunify_pre s wl -/
def tcunify_pre : spt infer_t → kcunifkont → Prop := fun s wl =>
  ∀ (tcunify_pre : spt infer_t → kcunifkont → Prop),
  (∀ s wl, (∀ v0 v1, wl = v0::v1 → ∀ v0' v1', v0 = (v0',v1') → (v0' = [] → v1' = [] → tcunify_pre s v1) ∧ ∀ v0'' v1'', v0' = v0''::v1'' → ∀ v0' v1'₃', v1' = v0'::v1'₃' → tcwalk_pre s v0'' ∧ ∀ v, v = tcwalk s v0'' → (∀ v0, v = Infer_Tvar_db v0 → tcwalk_pre s v0' ∧ ∀ v, v = tcwalk s v0' → (∀ v0', v = Infer_Tvar_db v0' → v0 = v0' → tcunify_pre s ((v1'',v1'₃')::v1)) ∧ ∀ v0', v = Infer_Tuvar v0' → tcunify_pre (sptree.insert v0' (Infer_Tvar_db v0) s) ((v1'',v1'₃')::v1)) ∧ (∀ v0 v1'₄', v = Infer_Tapp v0 v1'₄' → tcwalk_pre s v0' ∧ ∀ v, v = tcwalk s v0' → (∀ v0' v1'₅', v = Infer_Tapp v0' v1'₅' → v1'₄' = v1'₅' → tcunify_pre s ((v0,v0')::(v1'',v1'₃')::v1)) ∧ ∀ v0', v = Infer_Tuvar v0' → tcocwl_pre s v0' [v0] ∧ (¬tcocwl s v0' [v0] → tcunify_pre (sptree.insert v0' (Infer_Tapp v0 v1'₄') s) ((v1'',v1'₃')::v1))) ∧ ∀ v0, v = Infer_Tuvar v0 → tcwalk_pre s v0' ∧ ∀ v, v = tcwalk s v0' → (∀ v0', v = Infer_Tvar_db v0' → tcunify_pre (sptree.insert v0 (Infer_Tvar_db v0') s) ((v1'',v1'₃')::v1)) ∧ (∀ v0' v1'₄', v = Infer_Tapp v0' v1'₄' → tcocwl_pre s v0 [v0'] ∧ (¬tcocwl s v0 [v0'] → tcunify_pre (sptree.insert v0 (Infer_Tapp v0' v1'₄') s) ((v1'',v1'₃')::v1))) ∧ ∀ v0', v = Infer_Tuvar v0' → (v0 = v0' → tcunify_pre s ((v1'',v1'₃')::v1)) ∧ (v0 ≠ v0' → tcunify_pre (sptree.insert v0 (Infer_Tuvar v0') s) ((v1'',v1'₃')::v1))) → tcunify_pre s wl) →
  tcunify_pre s wl
/- HOL4: ∀s t1 t2. cwfs s ∧ tcunify_pre s [([t1],[t2])] ⇒ cunify_pre s t1 t2 -/
inductive cunify_pre : spt infer_t → infer_t → infer_t → Prop where
  | intro : cwfs s ∧ tcunify_pre s [([t1],[t2])] → cunify_pre s t1 t2

/- HOL4: (∀s its k.
     (∀v0 v1.
        k = v0::v1 ⇒
        (∀v0'. v0 = DBk v0' ⇒ tcwalkstar_p2_pre s (Infer_Tvar_db v0'::its) v1) ∧
        (∀v0' v1'. v0 = APPk v0' v1' ⇒ tcwalkstar_p2_pre s (Infer_Tapp v0' v1'::its) v1) ∧
        (∀v0'. v0 = UVk v0' ⇒ tcwalkstar_p2_pre s (Infer_Tuvar v0'::its) v1) ∧
        ∀v0' v1'. v0 = CONSk v0' v1' ⇒ tcwalkstar_p1_pre s v0' (APPk its v1'::v1)) ⇒
     tcwalkstar_p2_pre s its k) ∧
  ∀s its k.
    (its = [] ⇒ tcwalkstar_p2_pre s [] k) ∧
    (∀v0 v1.
       its = v0::v1 ⇒
       (∀v0'. v0 = Infer_Tvar_db v0' ⇒ tcwalkstar_p1_pre s v1 (DBk v0'::k)) ∧
       (∀v0' v1'. v0 = Infer_Tapp v0' v1' ⇒ tcwalkstar_p1_pre s v0' (CONSk v1 v1'::k)) ∧
       ∀v0'.
         v0 = Infer_Tuvar v0' ⇒
         tcvwalk_pre s v0' ∧
         ∀v. v = tcvwalk s v0' ⇒
             (∀v0. v = Infer_Tvar_db v0 ⇒ tcwalkstar_p1_pre s v1 (DBk v0::k)) ∧
             (∀v0 v1'. v = Infer_Tapp v0 v1' ⇒ tcwalkstar_p1_pre s v0 (CONSk v1 v1'::k)) ∧
             ∀v0. v = Infer_Tuvar v0 ⇒ tcwalkstar_p1_pre s v1 (UVk v0::k)) ⇒
    tcwalkstar_p1_pre s its k -/
def tcwalkstar_p2_pre : spt infer_t → List infer_t → List kclkont → Prop := fun s its k =>
  ∀ (tcwalkstar_p2_pre : spt infer_t → List infer_t → List kclkont → Prop) (tcwalkstar_p1_pre : spt infer_t → List infer_t → List kclkont → Prop),
  (∀ s its k, (∀ v0 v1, k = v0::v1 → (∀ v0', v0 = DBk v0' → tcwalkstar_p2_pre s (Infer_Tvar_db v0'::its) v1) ∧ (∀ v0' v1', v0 = APPk v0' v1' → tcwalkstar_p2_pre s (Infer_Tapp v0' v1'::its) v1) ∧ (∀ v0', v0 = UVk v0' → tcwalkstar_p2_pre s (Infer_Tuvar v0'::its) v1) ∧ ∀ v0' v1', v0 = CONSk v0' v1' → tcwalkstar_p1_pre s v0' (APPk its v1'::v1)) → tcwalkstar_p2_pre s its k) →
  (∀ s its k, (its = [] → tcwalkstar_p2_pre s [] k) ∧ (∀ v0 v1, its = v0::v1 → (∀ v0', v0 = Infer_Tvar_db v0' → tcwalkstar_p1_pre s v1 (DBk v0'::k)) ∧ (∀ v0' v1', v0 = Infer_Tapp v0' v1' → tcwalkstar_p1_pre s v0' (CONSk v1 v1'::k)) ∧ ∀ v0', v0 = Infer_Tuvar v0' → tcvwalk_pre s v0' ∧ ∀ v, v = tcvwalk s v0' → (∀ v0, v = Infer_Tvar_db v0 → tcwalkstar_p1_pre s v1 (DBk v0::k)) ∧ (∀ v0 v1', v = Infer_Tapp v0 v1' → tcwalkstar_p1_pre s v0 (CONSk v1 v1'::k)) ∧ ∀ v0, v = Infer_Tuvar v0 → tcwalkstar_p1_pre s v1 (UVk v0::k)) → tcwalkstar_p1_pre s its k) →
  tcwalkstar_p2_pre s its k
def tcwalkstar_p1_pre : spt infer_t → List infer_t → List kclkont → Prop := fun s its k =>
  ∀ (tcwalkstar_p2_pre : spt infer_t → List infer_t → List kclkont → Prop) (tcwalkstar_p1_pre : spt infer_t → List infer_t → List kclkont → Prop),
  (∀ s its k, (∀ v0 v1, k = v0::v1 → (∀ v0', v0 = DBk v0' → tcwalkstar_p2_pre s (Infer_Tvar_db v0'::its) v1) ∧ (∀ v0' v1', v0 = APPk v0' v1' → tcwalkstar_p2_pre s (Infer_Tapp v0' v1'::its) v1) ∧ (∀ v0', v0 = UVk v0' → tcwalkstar_p2_pre s (Infer_Tuvar v0'::its) v1) ∧ ∀ v0' v1', v0 = CONSk v0' v1' → tcwalkstar_p1_pre s v0' (APPk its v1'::v1)) → tcwalkstar_p2_pre s its k) →
  (∀ s its k, (its = [] → tcwalkstar_p2_pre s [] k) ∧ (∀ v0 v1, its = v0::v1 → (∀ v0', v0 = Infer_Tvar_db v0' → tcwalkstar_p1_pre s v1 (DBk v0'::k)) ∧ (∀ v0' v1', v0 = Infer_Tapp v0' v1' → tcwalkstar_p1_pre s v0' (CONSk v1 v1'::k)) ∧ ∀ v0', v0 = Infer_Tuvar v0' → tcvwalk_pre s v0' ∧ ∀ v, v = tcvwalk s v0' → (∀ v0, v = Infer_Tvar_db v0 → tcwalkstar_p1_pre s v1 (DBk v0::k)) ∧ (∀ v0 v1', v = Infer_Tapp v0 v1' → tcwalkstar_p1_pre s v0 (CONSk v1 v1'::k)) ∧ ∀ v0, v = Infer_Tuvar v0 → tcwalkstar_p1_pre s v1 (UVk v0::k)) → tcwalkstar_p1_pre s its k) →
  tcwalkstar_p1_pre s its k
/- HOL4: ∀s it. cwfs s ∧ tcwalkstar_p1_pre s [it] [] ∧ tcwalkstar_p1 s [it] [] ≠ [] ⇒ cwalkstar_pre s it -/
inductive cwalkstar_pre : spt infer_t → infer_t → Prop where
  | intro : cwfs s ∧ tcwalkstar_p1_pre s [it] [] ∧ tcwalkstar_p1 s [it] [] ≠ [] → cwalkstar_pre s it

/- HOL4: ∀cv_s cv_n.
    cv_tcvwalk cv_s cv_n =
    (let
       cv0 = cv_lookup cv_n cv_s
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_snd cv0)))
            (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_snd cv0))) (cv_tcvwalk cv_s (cv_snd (cv_snd cv0)))
               (cv$Pair (cv$Num 1) (cv$Pair (cv_fst (cv_snd (cv_snd cv0))) (cv_snd (cv_snd (cv_snd cv0))))))
            (cv_if (cv_ispair (cv_snd cv0)) (cv$Pair (cv$Num 0) (cv_snd (cv_snd cv0))) (cv$Num 0)))
         (cv$Pair (cv$Num 2) cv_n)) -/
private def run_tcvwalk (x : cv × cv) : Sum (cv × cv) cv :=
  let (cv_s, cv_n) := x
  (let cv0 := (cv_lookup cv_n cv_s); (if c2b (cv_ispair cv0) then (if c2b (cv_lt (cv.Num 0) (cv_fst (cv_snd cv0))) then (if c2b (cv_lt (cv.Num 1) (cv_fst (cv_snd cv0))) then (.inl (cv_s, (cv_snd (cv_snd cv0)))) else (.inr (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd (cv_snd cv0))) (cv_snd (cv_snd (cv_snd cv0))))))) else (if c2b (cv_ispair (cv_snd cv0)) then (.inr (cv.Pair (cv.Num 0) (cv_snd (cv_snd cv0)))) else (.inr (cv.Num 0)))) else (.inr (cv.Pair (cv.Num 2) cv_n))))

def cv_tcvwalk (cv_s cv_n : cv) : cv :=
  TAILREC run_tcvwalk (cv_s, cv_n)

/- HOL4: ∀cv_s cv_it.
    cv_tcwalk cv_s cv_it =
    cv_if (cv_lt (cv$Num 0) (cv_fst cv_it))
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_it)) (cv_tcvwalk cv_s (cv_snd cv_it))
         (cv$Pair (cv$Num 1) (cv$Pair (cv_fst (cv_snd cv_it)) (cv_snd (cv_snd cv_it)))))
      (cv_if (cv_ispair cv_it) (cv$Pair (cv$Num 0) (cv_snd cv_it)) (cv$Num 0)) -/
def cv_tcwalk (cv_s cv_it : cv) : cv :=
  (cv_if (cv_lt (cv.Num 0) (cv_fst cv_it)) (cv_if (cv_lt (cv.Num 1) (cv_fst cv_it)) (cv_tcvwalk cv_s (cv_snd cv_it)) (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd cv_it)) (cv_snd (cv_snd cv_it))))) (cv_if (cv_ispair cv_it) (cv.Pair (cv.Num 0) (cv_snd cv_it)) (cv.Num 0)))

/- HOL4: ∀cv_s cv_n cv_is.
    cv_tcocwl cv_s cv_n cv_is =
    cv_if (cv_ispair cv_is)
      (cv_if (cv_ispair (cv_fst cv_is))
         (let
            cv0 = cv_tcwalk cv_s (cv_fst (cv_fst cv_is))
          in
            cv_if (cv_lt (cv$Num 0) (cv_fst cv0))
              (cv_if (cv_lt (cv$Num 1) (cv_fst cv0))
                 (cv_if (cv_eq cv_n (cv_snd cv0)) (cv$Num 1)
                    (cv_tcocwl cv_s cv_n (cv$Pair (cv_snd (cv_fst cv_is)) (cv_snd cv_is))))
                 (cv_tcocwl cv_s cv_n (cv$Pair (cv_fst (cv_snd cv0)) (cv$Pair (cv_snd (cv_fst cv_is)) (cv_snd cv_is)))))
              (cv_if (cv_ispair cv0) (cv_tcocwl cv_s cv_n (cv$Pair (cv_snd (cv_fst cv_is)) (cv_snd cv_is))) (cv$Num 0)))
         (cv_tcocwl cv_s cv_n (cv_snd cv_is))) (cv$Num 0) -/
private def run_tcocwl (x : cv × cv × cv) : Sum (cv × cv × cv) cv :=
  let (cv_s, cv_n, cv_is) := x
  (if c2b (cv_ispair cv_is) then (if c2b (cv_ispair (cv_fst cv_is)) then (let cv0 := (cv_tcwalk cv_s (cv_fst (cv_fst cv_is))); (if c2b (cv_lt (cv.Num 0) (cv_fst cv0)) then (if c2b (cv_lt (cv.Num 1) (cv_fst cv0)) then (if c2b (cv_eq cv_n (cv_snd cv0)) then (.inr (cv.Num 1)) else (.inl (cv_s, cv_n, (cv.Pair (cv_snd (cv_fst cv_is)) (cv_snd cv_is))))) else (.inl (cv_s, cv_n, (cv.Pair (cv_fst (cv_snd cv0)) (cv.Pair (cv_snd (cv_fst cv_is)) (cv_snd cv_is)))))) else (if c2b (cv_ispair cv0) then (.inl (cv_s, cv_n, (cv.Pair (cv_snd (cv_fst cv_is)) (cv_snd cv_is)))) else (.inr (cv.Num 0))))) else (.inl (cv_s, cv_n, (cv_snd cv_is)))) else (.inr (cv.Num 0)))

def cv_tcocwl (cv_s cv_n cv_is : cv) : cv :=
  TAILREC run_tcocwl (cv_s, cv_n, cv_is)

/- HOL4: ∀cv_s cv_wl.
    cv_tcunify cv_s cv_wl =
    cv_if (cv_ispair cv_wl)
      (cv_if (cv_ispair (cv_fst cv_wl))
         (cv_if (cv_ispair (cv_fst (cv_fst cv_wl)))
            (cv_if (cv_ispair (cv_snd (cv_fst cv_wl)))
               (let
                  cv0 = cv_tcwalk cv_s (cv_fst (cv_fst (cv_fst cv_wl)))
                in
                  cv_if (cv_lt (cv$Num 0) (cv_fst cv0))
                    (cv_if (cv_lt (cv$Num 1) (cv_fst cv0))
                       (let
                          cv1 = cv_tcwalk cv_s (cv_fst (cv_snd (cv_fst cv_wl)))
                        in
                          cv_if (cv_lt (cv$Num 0) (cv_fst cv1))
                            (cv_if (cv_lt (cv$Num 1) (cv_fst cv1))
                               (cv_if (cv_eq (cv_snd cv0) (cv_snd cv1))
                                  (cv_tcunify cv_s
                                     (cv$Pair
                                        (cv$Pair (cv_snd (cv_fst (cv_fst cv_wl))) (cv_snd (cv_snd (cv_fst cv_wl))))
                                        (cv_snd cv_wl)))
                                  (cv_tcunify (cv_insert (cv_snd cv0) (cv$Pair (cv$Num 2) (cv_snd cv1)) cv_s)
                                     (cv$Pair
                                        (cv$Pair (cv_snd (cv_fst (cv_fst cv_wl))) (cv_snd (cv_snd (cv_fst cv_wl))))
                                        (cv_snd cv_wl))))
                               (cv_if (cv_tcocwl cv_s (cv_snd cv0) (cv$Pair (cv_fst (cv_snd cv1)) (cv$Num 0)))
                                  (cv$Num 0)
                                  (cv_tcunify
                                     (cv_insert (cv_snd cv0)
                                        (cv$Pair (cv$Num 1) (cv$Pair (cv_fst (cv_snd cv1)) (cv_snd (cv_snd cv1)))) cv_s)
                                     (cv$Pair
                                        (cv$Pair (cv_snd (cv_fst (cv_fst cv_wl))) (cv_snd (cv_snd (cv_fst cv_wl))))
                                        (cv_snd cv_wl)))))
                            (cv_if (cv_ispair cv1)
                               (cv_tcunify (cv_insert (cv_snd cv0) (cv$Pair (cv$Num 0) (cv_snd cv1)) cv_s)
                                  (cv$Pair (cv$Pair (cv_snd (cv_fst (cv_fst cv_wl))) (cv_snd (cv_snd (cv_fst cv_wl))))
                                     (cv_snd cv_wl))) (cv$Num 0)))
                       (let
                          cv1 = cv_tcwalk cv_s (cv_fst (cv_snd (cv_fst cv_wl)))
                        in
                          cv_if (cv_lt (cv$Num 0) (cv_fst cv1))
                            (cv_if (cv_lt (cv$Num 1) (cv_fst cv1))
                               (cv_if (cv_tcocwl cv_s (cv_snd cv1) (cv$Pair (cv_fst (cv_snd cv0)) (cv$Num 0)))
                                  (cv$Num 0)
                                  (cv_tcunify
                                     (cv_insert (cv_snd cv1)
                                        (cv$Pair (cv$Num 1) (cv$Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0)))) cv_s)
                                     (cv$Pair
                                        (cv$Pair (cv_snd (cv_fst (cv_fst cv_wl))) (cv_snd (cv_snd (cv_fst cv_wl))))
                                        (cv_snd cv_wl))))
                               (cv_if (cv_eq (cv_snd (cv_snd cv0)) (cv_snd (cv_snd cv1)))
                                  (cv_tcunify cv_s
                                     (cv$Pair (cv$Pair (cv_fst (cv_snd cv0)) (cv_fst (cv_snd cv1)))
                                        (cv$Pair
                                           (cv$Pair (cv_snd (cv_fst (cv_fst cv_wl))) (cv_snd (cv_snd (cv_fst cv_wl))))
                                           (cv_snd cv_wl)))) (cv$Num 0))) (cv$Num 0)))
                    (cv_if (cv_ispair cv0)
                       (let
                          cv1 = cv_tcwalk cv_s (cv_fst (cv_snd (cv_fst cv_wl)))
                        in
                          cv_if (cv_lt (cv$Num 0) (cv_fst cv1))
                            (cv_if (cv_lt (cv$Num 1) (cv_fst cv1))
                               (cv_tcunify (cv_insert (cv_snd cv1) (cv$Pair (cv$Num 0) (cv_snd cv0)) cv_s)
                                  (cv$Pair (cv$Pair (cv_snd (cv_fst (cv_fst cv_wl))) (cv_snd (cv_snd (cv_fst cv_wl))))
                                     (cv_snd cv_wl))) (cv$Num 0))
                            (cv_if (cv_ispair cv1)
                               (cv_if (cv_eq (cv_snd cv0) (cv_snd cv1))
                                  (cv_tcunify cv_s
                                     (cv$Pair
                                        (cv$Pair (cv_snd (cv_fst (cv_fst cv_wl))) (cv_snd (cv_snd (cv_fst cv_wl))))
                                        (cv_snd cv_wl))) (cv$Num 0)) (cv$Num 0))) (cv$Num 0))) (cv$Num 0))
            (cv_if (cv_ispair (cv_snd (cv_fst cv_wl))) (cv$Num 0) (cv_tcunify cv_s (cv_snd cv_wl)))) (cv$Num 0))
      (cv$Pair (cv$Num 1) cv_s) -/
private def run_tcunify (x : cv × cv) : Sum (cv × cv) cv :=
  let (cv_s, cv_wl) := x
  (if c2b (cv_ispair cv_wl) then (if c2b (cv_ispair (cv_fst cv_wl)) then (if c2b (cv_ispair (cv_fst (cv_fst cv_wl))) then (if c2b (cv_ispair (cv_snd (cv_fst cv_wl))) then (let cv0 := (cv_tcwalk cv_s (cv_fst (cv_fst (cv_fst cv_wl)))); (if c2b (cv_lt (cv.Num 0) (cv_fst cv0)) then (if c2b (cv_lt (cv.Num 1) (cv_fst cv0)) then (let cv1 := (cv_tcwalk cv_s (cv_fst (cv_snd (cv_fst cv_wl)))); (if c2b (cv_lt (cv.Num 0) (cv_fst cv1)) then (if c2b (cv_lt (cv.Num 1) (cv_fst cv1)) then (if c2b (cv_eq (cv_snd cv0) (cv_snd cv1)) then (.inl (cv_s, (cv.Pair (cv.Pair (cv_snd (cv_fst (cv_fst cv_wl))) (cv_snd (cv_snd (cv_fst cv_wl)))) (cv_snd cv_wl)))) else (.inl ((cv_insert (cv_snd cv0) (cv.Pair (cv.Num 2) (cv_snd cv1)) cv_s), (cv.Pair (cv.Pair (cv_snd (cv_fst (cv_fst cv_wl))) (cv_snd (cv_snd (cv_fst cv_wl)))) (cv_snd cv_wl))))) else (if c2b (cv_tcocwl cv_s (cv_snd cv0) (cv.Pair (cv_fst (cv_snd cv1)) (cv.Num 0))) then (.inr (cv.Num 0)) else (.inl ((cv_insert (cv_snd cv0) (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd cv1)) (cv_snd (cv_snd cv1)))) cv_s), (cv.Pair (cv.Pair (cv_snd (cv_fst (cv_fst cv_wl))) (cv_snd (cv_snd (cv_fst cv_wl)))) (cv_snd cv_wl)))))) else (if c2b (cv_ispair cv1) then (.inl ((cv_insert (cv_snd cv0) (cv.Pair (cv.Num 0) (cv_snd cv1)) cv_s), (cv.Pair (cv.Pair (cv_snd (cv_fst (cv_fst cv_wl))) (cv_snd (cv_snd (cv_fst cv_wl)))) (cv_snd cv_wl)))) else (.inr (cv.Num 0))))) else (let cv1 := (cv_tcwalk cv_s (cv_fst (cv_snd (cv_fst cv_wl)))); (if c2b (cv_lt (cv.Num 0) (cv_fst cv1)) then (if c2b (cv_lt (cv.Num 1) (cv_fst cv1)) then (if c2b (cv_tcocwl cv_s (cv_snd cv1) (cv.Pair (cv_fst (cv_snd cv0)) (cv.Num 0))) then (.inr (cv.Num 0)) else (.inl ((cv_insert (cv_snd cv1) (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd cv0)) (cv_snd (cv_snd cv0)))) cv_s), (cv.Pair (cv.Pair (cv_snd (cv_fst (cv_fst cv_wl))) (cv_snd (cv_snd (cv_fst cv_wl)))) (cv_snd cv_wl))))) else (if c2b (cv_eq (cv_snd (cv_snd cv0)) (cv_snd (cv_snd cv1))) then (.inl (cv_s, (cv.Pair (cv.Pair (cv_fst (cv_snd cv0)) (cv_fst (cv_snd cv1))) (cv.Pair (cv.Pair (cv_snd (cv_fst (cv_fst cv_wl))) (cv_snd (cv_snd (cv_fst cv_wl)))) (cv_snd cv_wl))))) else (.inr (cv.Num 0)))) else (.inr (cv.Num 0))))) else (if c2b (cv_ispair cv0) then (let cv1 := (cv_tcwalk cv_s (cv_fst (cv_snd (cv_fst cv_wl)))); (if c2b (cv_lt (cv.Num 0) (cv_fst cv1)) then (if c2b (cv_lt (cv.Num 1) (cv_fst cv1)) then (.inl ((cv_insert (cv_snd cv1) (cv.Pair (cv.Num 0) (cv_snd cv0)) cv_s), (cv.Pair (cv.Pair (cv_snd (cv_fst (cv_fst cv_wl))) (cv_snd (cv_snd (cv_fst cv_wl)))) (cv_snd cv_wl)))) else (.inr (cv.Num 0))) else (if c2b (cv_ispair cv1) then (if c2b (cv_eq (cv_snd cv0) (cv_snd cv1)) then (.inl (cv_s, (cv.Pair (cv.Pair (cv_snd (cv_fst (cv_fst cv_wl))) (cv_snd (cv_snd (cv_fst cv_wl)))) (cv_snd cv_wl)))) else (.inr (cv.Num 0))) else (.inr (cv.Num 0))))) else (.inr (cv.Num 0))))) else (.inr (cv.Num 0))) else (if c2b (cv_ispair (cv_snd (cv_fst cv_wl))) then (.inr (cv.Num 0)) else (.inl (cv_s, (cv_snd cv_wl))))) else (.inr (cv.Num 0))) else (.inr (cv.Pair (cv.Num 1) cv_s)))

def cv_tcunify (cv_s cv_wl : cv) : cv :=
  TAILREC run_tcunify (cv_s, cv_wl)

/- HOL4: (∀cv_s cv_its cv_k.
     cv_tcwalkstar_p2 cv_s cv_its cv_k =
     cv_if (cv_ispair cv_k)
       (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_fst cv_k)))
          (cv_if (cv_lt (cv$Num 2) (cv_fst (cv_fst cv_k)))
             (cv_tcwalkstar_p1 cv_s (cv_fst (cv_snd (cv_fst cv_k)))
                (cv$Pair (cv$Pair (cv$Num 1) (cv$Pair cv_its (cv_snd (cv_snd (cv_fst cv_k))))) (cv_snd cv_k)))
             (cv_tcwalkstar_p2 cv_s (cv$Pair (cv$Pair (cv$Num 2) (cv_snd (cv_fst cv_k))) cv_its) (cv_snd cv_k)))
          (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst cv_k)))
             (cv_tcwalkstar_p2 cv_s
                (cv$Pair (cv$Pair (cv$Num 1) (cv$Pair (cv_fst (cv_snd (cv_fst cv_k))) (cv_snd (cv_snd (cv_fst cv_k)))))
                   cv_its) (cv_snd cv_k))
             (cv_if (cv_ispair (cv_fst cv_k))
                (cv_tcwalkstar_p2 cv_s (cv$Pair (cv$Pair (cv$Num 0) (cv_snd (cv_fst cv_k))) cv_its) (cv_snd cv_k))
                (cv$Num 0)))) cv_its) ∧
  ∀cv_s cv_its cv_k.
    cv_tcwalkstar_p1 cv_s cv_its cv_k =
    cv_if (cv_ispair cv_its)
      (cv_if (cv_lt (cv$Num 0) (cv_fst (cv_fst cv_its)))
         (cv_if (cv_lt (cv$Num 1) (cv_fst (cv_fst cv_its)))
            (let
               cv0 = cv_tcvwalk cv_s (cv_snd (cv_fst cv_its))
             in
               cv_if (cv_lt (cv$Num 0) (cv_fst cv0))
                 (cv_if (cv_lt (cv$Num 1) (cv_fst cv0))
                    (cv_tcwalkstar_p1 cv_s (cv_snd cv_its) (cv$Pair (cv$Pair (cv$Num 2) (cv_snd cv0)) cv_k))
                    (cv_tcwalkstar_p1 cv_s (cv_fst (cv_snd cv0))
                       (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv_snd cv_its) (cv_snd (cv_snd cv0)))) cv_k)))
                 (cv_if (cv_ispair cv0)
                    (cv_tcwalkstar_p1 cv_s (cv_snd cv_its) (cv$Pair (cv$Pair (cv$Num 0) (cv_snd cv0)) cv_k)) (cv$Num 0)))
            (cv_tcwalkstar_p1 cv_s (cv_fst (cv_snd (cv_fst cv_its)))
               (cv$Pair (cv$Pair (cv$Num 3) (cv$Pair (cv_snd cv_its) (cv_snd (cv_snd (cv_fst cv_its))))) cv_k)))
         (cv_if (cv_ispair (cv_fst cv_its))
            (cv_tcwalkstar_p1 cv_s (cv_snd cv_its) (cv$Pair (cv$Pair (cv$Num 0) (cv_snd (cv_fst cv_its))) cv_k))
            (cv$Num 0))) (cv_tcwalkstar_p2 cv_s (cv$Num 0) cv_k) -/
private def run_tcwalkstar_p2 (x : Bool × cv × cv × cv) : Sum (Bool × cv × cv × cv) cv :=
  let (phase, cv_s, cv_its, cv_k) := x
  if phase then (if c2b (cv_ispair cv_k) then (if c2b (cv_lt (cv.Num 1) (cv_fst (cv_fst cv_k))) then (if c2b (cv_lt (cv.Num 2) (cv_fst (cv_fst cv_k))) then (.inl (false, cv_s, (cv_fst (cv_snd (cv_fst cv_k))), (cv.Pair (cv.Pair (cv.Num 1) (cv.Pair cv_its (cv_snd (cv_snd (cv_fst cv_k))))) (cv_snd cv_k)))) else (.inl (true, cv_s, (cv.Pair (cv.Pair (cv.Num 2) (cv_snd (cv_fst cv_k))) cv_its), (cv_snd cv_k)))) else (if c2b (cv_lt (cv.Num 0) (cv_fst (cv_fst cv_k))) then (.inl (true, cv_s, (cv.Pair (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd (cv_fst cv_k))) (cv_snd (cv_snd (cv_fst cv_k))))) cv_its), (cv_snd cv_k))) else (if c2b (cv_ispair (cv_fst cv_k)) then (.inl (true, cv_s, (cv.Pair (cv.Pair (cv.Num 0) (cv_snd (cv_fst cv_k))) cv_its), (cv_snd cv_k))) else (.inr (cv.Num 0))))) else (.inr cv_its)) else (if c2b (cv_ispair cv_its) then (if c2b (cv_lt (cv.Num 0) (cv_fst (cv_fst cv_its))) then (if c2b (cv_lt (cv.Num 1) (cv_fst (cv_fst cv_its))) then (let cv0 := (cv_tcvwalk cv_s (cv_snd (cv_fst cv_its))); (if c2b (cv_lt (cv.Num 0) (cv_fst cv0)) then (if c2b (cv_lt (cv.Num 1) (cv_fst cv0)) then (.inl (false, cv_s, (cv_snd cv_its), (cv.Pair (cv.Pair (cv.Num 2) (cv_snd cv0)) cv_k))) else (.inl (false, cv_s, (cv_fst (cv_snd cv0)), (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv_snd cv_its) (cv_snd (cv_snd cv0)))) cv_k)))) else (if c2b (cv_ispair cv0) then (.inl (false, cv_s, (cv_snd cv_its), (cv.Pair (cv.Pair (cv.Num 0) (cv_snd cv0)) cv_k))) else (.inr (cv.Num 0))))) else (.inl (false, cv_s, (cv_fst (cv_snd (cv_fst cv_its))), (cv.Pair (cv.Pair (cv.Num 3) (cv.Pair (cv_snd cv_its) (cv_snd (cv_snd (cv_fst cv_its))))) cv_k)))) else (if c2b (cv_ispair (cv_fst cv_its)) then (.inl (false, cv_s, (cv_snd cv_its), (cv.Pair (cv.Pair (cv.Num 0) (cv_snd (cv_fst cv_its))) cv_k))) else (.inr (cv.Num 0)))) else (.inl (true, cv_s, (cv.Num 0), cv_k)))

def cv_tcwalkstar_p2 (cv_s cv_its cv_k : cv) : cv :=
  TAILREC run_tcwalkstar_p2 (true, cv_s, cv_its, cv_k)
def cv_tcwalkstar_p1 (cv_s cv_its cv_k : cv) : cv :=
  TAILREC run_tcwalkstar_p2 (false, cv_s, cv_its, cv_k)

/- HOL4: ∀cv_s cv_it. cv_cwalkstar cv_s cv_it = cv_fst (cv_tcwalkstar_p1 cv_s (cv$Pair cv_it (cv$Num 0)) (cv$Num 0)) -/
def cv_cwalkstar (cv_s cv_it : cv) : cv :=
  (cv_fst (cv_tcwalkstar_p1 cv_s (cv.Pair cv_it (cv.Num 0)) (cv.Num 0)))

/- HOL4: ∀cv_s cv_t1 cv_t2.
    cv_cunify cv_s cv_t1 cv_t2 =
    cv_tcunify cv_s (cv$Pair (cv$Pair (cv$Pair cv_t1 (cv$Num 0)) (cv$Pair cv_t2 (cv$Num 0))) (cv$Num 0)) -/
def cv_cunify (cv_s cv_t1 cv_t2 : cv) : cv :=
  (cv_tcunify cv_s (cv.Pair (cv.Pair (cv.Pair cv_t1 (cv.Num 0)) (cv.Pair cv_t2 (cv.Num 0))) (cv.Num 0)))
open fmsp sptree

/- HOL4: ∀s t. cwfs s ⇒ tcvwalk_pre s t -/
end unify_cv

namespace Aux.M8PartB
theorem wellFounded {α : Type} {r : α → α → Prop} (h : HOL.WF r) : WellFounded r := by
  constructor
  intro x
  apply Classical.byContradiction
  intro hx
  obtain ⟨y,hy,hm⟩ := h (fun a => ¬ Acc r a) ⟨x,hx⟩
  exact hy (.intro y (fun z hz => Classical.byContradiction (hm z hz)))
end Aux.M8PartB

namespace unify_cv
open HOL unify infer_t basis_cv fmsp sptree

theorem tcvwalk_pre_theorem :
    ∀ s t, cwfs s → tcvwalk_pre s t := by
  intro s n hw
  induction n using WellFounded.induction (Aux.M8PartB.wellFounded (WF_cvwalkR s n hw)) with
  | h n ih =>
    apply tcvwalk_pre.intro
    rintro _ rfl _ he v' rfl
    exact ih v' (cvwalk_ensures_decrease s n v' ⟨hw, by simp [cvwalk_code, he]⟩)

/- HOL4: cwfs s ⇒ tcwalk_pre s t -/
theorem tcwalk_pre_theorem (s : spt infer_t) (t : infer_t) :
    cwfs s → tcwalk_pre s t := by
  intro hw
  apply tcwalk_pre.intro
  intro v hv
  subst t
  exact tcvwalk_pre_theorem s v hw

/- HOL4: ∀s n wl. cwfs s ⇒ tcocwl_pre s n wl -/
theorem tcocwl_pre_theorem :
    ∀ s n wl, cwfs s → tcocwl_pre s n wl := by
  intro s n wl hw P hp
  induction wl using WellFounded.induction (Aux.M8PartB.wellFounded (WF_kcocwlR s n hw)) with
  | h wl ih =>
    apply hp
    rintro l ls rfl
    constructor
    · rintro rfl
      exact ih ls (kcocwl_ensures_decrease _ _ _ _ ⟨hw,rfl⟩)
    · rintro t ts rfl
      refine ⟨tcwalk_pre_theorem _ _ hw, ?_⟩
      rintro v rfl
      refine ⟨?_,?_,?_⟩
      all_goals
        intros
        apply ih
        apply kcocwl_ensures_decrease
        exact ⟨hw, by simp_all [kcocwl_code]⟩

end unify_cv

namespace Aux.M8PartB
open HOL unify infer_t unify_cv

theorem walkstarBoth (s : spt infer_t) (hw : cwfs s) (ts : List infer_t) (ks : List kclkont) :
    tcwalkstar_p1_pre s ts ks ∧ tcwalkstar_p2_pre s ts ks := by
  have step (p : Prop × List infer_t × List kclkont) :
      if p.1 then tcwalkstar_p2_pre s p.2.1 p.2.2 else tcwalkstar_p1_pre s p.2.1 p.2.2 := by
    induction p using WellFounded.induction (Aux.M8PartB.wellFounded (WF_kcwalkstarwlR s hw)) with
    | h p ih =>
      have next (b : Prop) xs k (e : kcwalkstarwl_code s p = Sum.inl (b,xs,k)) :
          if b then tcwalkstar_p2_pre s xs k else tcwalkstar_p1_pre s xs k := by
        apply ih (b,xs,k)
        apply kcwalkstarwl_ensures_decrease
        exact ⟨by cases p; exact hw, e⟩
      rcases p with ⟨v,xs,k⟩
      by_cases hv : v
      · rw [show v = True from eq_true hv] at next ⊢
        simp only [if_true] at *
        intro P Q hp hq
        apply hp
        rintro a l rfl
        refine ⟨?_,?_,?_,?_⟩
        · rintro i rfl
          have h := next True (.Infer_Tvar_db i :: xs) l (by simp [kcwalkstarwl_code])
          rw [if_pos trivial] at h
          exact h P Q hp hq
        · rintro us i rfl
          have h := next True (.Infer_Tapp us i :: xs) l (by simp [kcwalkstarwl_code])
          rw [if_pos trivial] at h
          exact h P Q hp hq
        · rintro i rfl
          have h := next True (.Infer_Tuvar i :: xs) l (by simp [kcwalkstarwl_code])
          rw [if_pos trivial] at h
          exact h P Q hp hq
        · rintro us i rfl
          have h := next False us (.APPk xs i :: l) (by simp [kcwalkstarwl_code])
          rw [if_neg id] at h
          exact h P Q hp hq
      · rw [show v = False from eq_false hv] at next ⊢
        simp only [if_false]
        intro P Q hp hq
        apply hq
        constructor
        · rintro rfl
          have h := next True [] k (by simp [kcwalkstarwl_code])
          rw [if_pos trivial] at h
          exact h P Q hp hq
        · rintro a l rfl
          refine ⟨?_,?_,?_⟩
          · rintro i rfl
            have h := next False l (.DBk i :: k) (by simp [kcwalkstarwl_code,tcwalk])
            rw [if_neg id] at h
            exact h P Q hp hq
          · rintro us i rfl
            have h := next False us (.CONSk l i :: k) (by simp [kcwalkstarwl_code,tcwalk])
            rw [if_neg id] at h
            exact h P Q hp hq
          · rintro i rfl
            refine ⟨tcvwalk_pre_theorem _ _ hw, ?_⟩
            rintro u rfl
            refine ⟨?_,?_,?_⟩
            · intro j he
              have h := next False l (.DBk j :: k) (by simp [kcwalkstarwl_code,tcwalk,he])
              rw [if_neg id] at h
              exact h P Q hp hq
            · intro us j he
              have h := next False us (.CONSk l j :: k) (by simp [kcwalkstarwl_code,tcwalk,he])
              rw [if_neg id] at h
              exact h P Q hp hq
            · intro j he
              have h := next False l (.UVk j :: k) (by simp [kcwalkstarwl_code,tcwalk,he])
              rw [if_neg id] at h
              exact h P Q hp hq
  exact ⟨by simpa using step (False,ts,ks), by simpa using step (True,ts,ks)⟩
end Aux.M8PartB

namespace unify_cv
open HOL unify infer_t basis_cv fmsp sptree


/- HOL4: cwfs s ⇒ (tcwalkstar_p1_pre s its ks ⇔
              ∀v its' ks'. kcwalkstarwl_code s (F, its, ks) =
                           INL (v,its',ks') ⇒
                           (v ⇒ tcwalkstar_p2_pre s its' ks') ∧
                           (¬v ⇒ tcwalkstar_p1_pre s its' ks')) -/
theorem tcwalkstar_p1_pre_thm (s : spt infer_t) (its : List infer_t) (ks : List kclkont) :
    cwfs s → (tcwalkstar_p1_pre s its ks ↔
                  ∀ v its' ks', kcwalkstarwl_code s (False, its, ks) =
                               Sum.inl (v,its',ks') →
                               (v → tcwalkstar_p2_pre s its' ks') ∧
                               (¬v → tcwalkstar_p1_pre s its' ks')) := by
  intro hw
  exact iff_of_true (Aux.M8PartB.walkstarBoth s hw its ks).1
    (fun _ xs k _ => ⟨fun _ => (Aux.M8PartB.walkstarBoth s hw xs k).2,
      fun _ => (Aux.M8PartB.walkstarBoth s hw xs k).1⟩)

/- HOL4: cwfs s ⇒ (tcwalkstar_p2_pre s its ks ⇔
              ∀v its' ks'. kcwalkstarwl_code s (T, its, ks) =
                           INL (v,its',ks') ⇒
                           (v ⇒ tcwalkstar_p2_pre s its' ks') ∧
                           (¬v ⇒ tcwalkstar_p1_pre s its' ks')) -/
theorem tcwalkstar_p2_pre_thm (s : spt infer_t) (its : List infer_t) (ks : List kclkont) :
    cwfs s → (tcwalkstar_p2_pre s its ks ↔
                  ∀ v its' ks', kcwalkstarwl_code s (True, its, ks) =
                               Sum.inl (v,its',ks') →
                               (v → tcwalkstar_p2_pre s its' ks') ∧
                               (¬v → tcwalkstar_p1_pre s its' ks')) := by
  intro hw
  exact iff_of_true (Aux.M8PartB.walkstarBoth s hw its ks).2
    (fun _ xs k _ => ⟨fun _ => (Aux.M8PartB.walkstarBoth s hw xs k).2,
      fun _ => (Aux.M8PartB.walkstarBoth s hw xs k).1⟩)

/- HOL4: ∀s its ks. cwfs s ⇒
             tcwalkstar_p1_pre s its ks ∧ tcwalkstar_p2_pre s its ks -/
theorem tcwalkstar_pre :
    ∀ s its ks, cwfs s →
                 tcwalkstar_p1_pre s its ks ∧ tcwalkstar_p2_pre s its ks := by
  exact fun s ts ks hw => Aux.M8PartB.walkstarBoth s hw ts ks

/- HOL4: ∀s it. cwalkstar_pre s it ⇔ cwfs s ∧ tcwalkstar_p1_pre s [it] [] ∧ tcwalkstar_p1 s [it] [] ≠ [] -/
theorem tcwalkstar_pre_def :
    ∀ s it, cwalkstar_pre s it ↔ cwfs s ∧ tcwalkstar_p1_pre s [it] [] ∧ tcwalkstar_p1 s [it] [] ≠ [] := by
  intro s it
  constructor
  · intro h
    cases h with
    | intro h => exact h
  · intro h
    exact cwalkstar_pre.intro h

/- HOL4: cwfs s ⇒
  (tcunify_pre s wl ⇔
     ∀s' wl'. cunify_code (s,wl) = INL (s',wl') ⇒ tcunify_pre s' wl') -/
theorem tcunify_pre_thm (s : spt infer_t) (wl : kcunifkont) :
    cwfs s →
      (tcunify_pre s wl ↔
         ∀ s' wl', cunify_code (s,wl) = Sum.inl (s',wl') → tcunify_pre s' wl') := by
  intro hw
  have total : ∀ p : spt infer_t × kcunifkont, cwfs p.1 → tcunify_pre p.1 p.2 := by
    intro p
    induction p using WellFounded.induction (Aux.M8PartB.wellFounded WF_kcunifywlR) with
    | h p ih =>
      rcases p with ⟨m,k⟩
      intro hm R step
      have next (m' : spt infer_t) k' (e : cunify_code (m,k) = Sum.inl (m',k')) :
          R m' k' :=
        ih (m',k') (kcunifywl_ensures_decrease _ _ ⟨hm,e⟩)
          (kcunifywl_preserves_precond (m,k) (m',k') ⟨hm,e⟩) R step
      apply step
      rintro _ tail rfl l r rfl
      constructor
      · rintro rfl rfl
        exact next _ _ rfl
      rintro x xs rfl y ys rfl
      refine ⟨tcwalk_pre_theorem _ _ hm, ?_⟩
      rintro _ rfl
      refine ⟨?_, ?_, ?_⟩
      · intro a ha
        refine ⟨tcwalk_pre_theorem _ _ hm, ?_⟩
        rintro _ rfl
        constructor
        · rintro b hb rfl
          apply next
          simp [cunify_code,ha,hb]
        · intro b hb
          apply next
          simp [cunify_code,ha,hb]
      · intro l a ha
        refine ⟨tcwalk_pre_theorem _ _ hm, ?_⟩
        rintro _ rfl
        constructor
        · rintro r b hb rfl
          apply next
          simp [cunify_code,ha,hb]
        · intro b hb
          refine ⟨tcocwl_pre_theorem _ _ _ hm, fun h => next _ _ ?_⟩
          simp [cunify_code,ha,hb,h]
      · intro a ha
        refine ⟨tcwalk_pre_theorem _ _ hm, ?_⟩
        rintro _ rfl
        refine ⟨?_,?_,?_⟩
        · intro b hb
          apply next
          simp [cunify_code,ha,hb]
        · intro r b hb
          refine ⟨tcocwl_pre_theorem _ _ _ hm, fun h => next _ _ ?_⟩
          simp [cunify_code,ha,hb,h]
        · intro b hb
          constructor <;> intro h <;> apply next <;> simp [cunify_code,ha,hb,h]
  exact ⟨fun _ u v e => total (u,v) (kcunifywl_preserves_precond (s,wl) (u,v) ⟨hw,e⟩),
    fun _ => total (s,wl) hw⟩

/- HOL4: ∀s wl. cwfs s ⇒ tcunify_pre s wl -/
theorem tcunify_pre_theorem :
    ∀ s wl, cwfs s → tcunify_pre s wl := by
  intro s wl
  suffices ∀ p : spt infer_t × kcunifkont, cwfs p.1 → tcunify_pre p.1 p.2 from this (s,wl)
  intro p
  induction p using WellFounded.induction (Aux.M8PartB.wellFounded WF_kcunifywlR) with
  | h p ih =>
    rcases p with ⟨u,k⟩
    intro hw
    apply (tcunify_pre_thm u k hw).mpr
    intro u' k' e
    exact ih (u',k') (kcunifywl_ensures_decrease _ _ ⟨hw,e⟩)
      (kcunifywl_preserves_precond (u,k) (u',k') ⟨hw,e⟩)

/- HOL4: cunify_pre s t1 t2 ⇔ cwfs s -/
theorem cunify_pre_theorem (s : spt infer_t) (t1 t2 : infer_t) :
    cunify_pre s t1 t2 ↔ cwfs s := by
  constructor
  · rintro ⟨h⟩
    exact h.1
  · exact fun h => .intro ⟨h,tcunify_pre_theorem _ _ h⟩

/- HOL4: from_option f (OPTION_MAP g x) = from_option (f o g) x -/
theorem from_option_OPTION_MAP {α β : Type} (f : β → cv) (g : α → β) (x : Option α) :
    from_option f (OPTION_MAP g x) = from_option (f ∘ g) x := by
  cases x <;> rfl

/- HOL4: sp2fm (map encode_infer_t (fromAList (fmap_to_alist s))) =
  encode_infer_t o_f s -/
theorem to_encode_infer_t_o_f (s : fmap Nat infer_t) :
    sp2fm (sptree.map encode_infer_t (fromAList (fmap_to_alist s))) =
      o_f encode_infer_t s := by
  rw [sp2fm_map, Aux.M8PartB.mapRoundtrip]

/- HOL4: t_wfs s ⇒ cwfs (fromAList (fmap_to_alist s)) -/
theorem t_wfs_IMP_cwfs (s : fmap Nat infer_t) :
    t_wfs s → cwfs (fromAList (fmap_to_alist s)) := by
  intro h
  refine ⟨by simpa only [rmfmap.swfs,to_encode_infer_t_o_f] using h, ?_⟩
  generalize fmap_to_alist s = l
  induction l with
  | nil => trivial
  | cons a l ih => exact Aux.M3PartA.wf_insert _ _ _ ih

/- HOL4: t_wfs s ⇒
  from_option (from_fmap from_infer_t) (t_unify s t1 t2) =
  cv_cunify (from_fmap from_infer_t s) (from_infer_t t1) (from_infer_t t2) -/
end unify_cv

namespace Aux.M8PartB
open HOL unify infer_t unify_cv sptree

theorem tailStep {α β : Type} [Nonempty β] (f : α → Sum α β) (x : α) :
    TAILREC f x = TAILCALL f (TAILREC f) x := (TAILREC_pick f).property x

theorem encodeList (ts : List infer_t) :
    from_infer_t_infer_t_infer_t___1 ts = from_list from_infer_t ts := by
  induction ts <;> simp_all [from_infer_t_infer_t_infer_t___1, from_list, from_infer_t]

theorem encodeVar (s : spt infer_t) (n : Nat) (h : tcvwalk_pre s n) :
    from_infer_t (tcvwalk s n) =
    cv_tcvwalk (from_sptree_sptree_spt from_infer_t s) (.Num n) := by
  induction h with
  | @intro n s _ ih =>
    rw [tcvwalk_thm, cv_tcvwalk, tailStep]
    simp only [TAILCALL, run_tcvwalk, MCUPartB.cvLookup]
    cases he : sptree.lookup n s with
    | none => simp [from_option,from_infer_t,from_infer_t_infer_t_infer_t,cv_ispair,c2b]
    | some t =>
      cases t <;> simp [from_option,from_infer_t,from_infer_t_infer_t_infer_t,
        cv_ispair,c2b,cv_fst,cv_snd,cv_lt]
      exact ih _ rfl _ he _ rfl

theorem encodeWalk (s : spt infer_t) (t : infer_t) (h : tcwalk_pre s t) :
    from_infer_t (tcwalk s t) =
    cv_tcwalk (from_sptree_sptree_spt from_infer_t s) (from_infer_t t) := by
  obtain ⟨h⟩ := h
  cases t <;> simp [tcwalk,cv_tcwalk,from_infer_t,from_infer_t_infer_t_infer_t,
    cv_if,cv_lt,cv_fst,cv_snd,cv_ispair,c2b]
  exact encodeVar s _ (h _ rfl)

theorem encodeOccurs (s : spt infer_t) (n : Nat) (xs : kcockont) (h : tcocwl_pre s n xs) :
    b2c (tcocwl s n xs) = cv_tcocwl (from_sptree_sptree_spt from_infer_t s) (.Num n)
      (from_list (from_list from_infer_t) xs) := by
  apply h (fun m k l => b2c (tcocwl m k l) = cv_tcocwl (from_sptree_sptree_spt from_infer_t m)
    (.Num k) (from_list (from_list from_infer_t) l))
  intro m k l ih
  rw [tcocwl_thm, cv_tcocwl, tailStep]
  cases l with
  | nil => simp [TAILCALL,run_tcocwl,from_list,cv_ispair,c2b,b2c]
  | cons ts rest =>
    obtain ⟨nil,cons⟩ := ih _ _ rfl
    cases ts with
    | nil =>
      simp [TAILCALL,run_tcocwl,from_list,cv_ispair,cv_fst,cv_snd,c2b]
      exact nil rfl
    | cons t ts =>
      obtain ⟨ht,ih'⟩ := cons _ _ rfl
      obtain ⟨db,app,uv⟩ := ih' _ rfl
      simp only [TAILCALL,run_tcocwl,from_list,cv_fst,cv_snd,← encodeWalk _ _ ht]
      cases he : tcwalk m t with
      | Infer_Tvar_db i =>
        simp [from_infer_t,from_infer_t_infer_t_infer_t,cv_ispair,c2b,cv_lt,cv_fst,cv_snd]
        exact db i he
      | Infer_Tapp l i =>
        simp [from_infer_t,from_infer_t_infer_t_infer_t,cv_ispair,c2b,cv_lt,cv_fst,cv_snd,encodeList]
        exact app l i he
      | Infer_Tuvar i =>
        by_cases e : k = i
        · simp [e,from_infer_t,from_infer_t_infer_t_infer_t,cv_ispair,c2b,cv_lt,cv_fst,cv_snd,cv_eq,b2c]
        · simp [e,from_infer_t,from_infer_t_infer_t_infer_t,cv_ispair,c2b,cv_lt,cv_fst,cv_snd,cv_eq,b2c]
          exact uv i he e

set_option maxHeartbeats 1000000 in
theorem encodePhases (s : spt infer_t) (ts : List infer_t) (k : List kclkont) :
    (tcwalkstar_p2_pre s ts k →
     from_list from_infer_t (tcwalkstar_p2 s ts k) =
     cv_tcwalkstar_p2 (from_sptree_sptree_spt from_infer_t s) (from_list from_infer_t ts)
       (from_list from_unify_unify_kclkont k)) ∧
    (tcwalkstar_p1_pre s ts k →
     from_list from_infer_t (tcwalkstar_p1 s ts k) =
     cv_tcwalkstar_p1 (from_sptree_sptree_spt from_infer_t s) (from_list from_infer_t ts)
       (from_list from_unify_unify_kclkont k)) := by
  let P := fun m l c => from_list from_infer_t (tcwalkstar_p2 m l c) =
    cv_tcwalkstar_p2 (from_sptree_sptree_spt from_infer_t m) (from_list from_infer_t l)
      (from_list from_unify_unify_kclkont c)
  let Q := fun m l c => from_list from_infer_t (tcwalkstar_p1 m l c) =
    cv_tcwalkstar_p1 (from_sptree_sptree_spt from_infer_t m) (from_list from_infer_t l)
      (from_list from_unify_unify_kclkont c)
  have stepP : (∀ s its k, (∀ v0 v1, k = v0::v1 → (∀ v0', v0 = DBk v0' → P s (Infer_Tvar_db v0'::its) v1) ∧ (∀ v0' v1', v0 = APPk v0' v1' → P s (Infer_Tapp v0' v1'::its) v1) ∧ (∀ v0', v0 = UVk v0' → P s (Infer_Tuvar v0'::its) v1) ∧ ∀ v0' v1', v0 = CONSk v0' v1' → Q s v0' (APPk its v1'::v1)) → P s its k) := by
    intro m l c ih
    unfold P
    rw [tcwalkstarwl_thm.1, cv_tcwalkstar_p2, tailStep]
    cases c with
    | nil => simp [TAILCALL,run_tcwalkstar_p2,from_list,cv_ispair,c2b]
    | cons a c =>
      obtain ⟨db,app,uv,cons⟩ := ih _ _ rfl
      cases a <;> simp [TAILCALL,run_tcwalkstar_p2,from_list,from_unify_unify_kclkont,
        cv_ispair,cv_fst,cv_snd,cv_lt,c2b]
      · exact db _ rfl
      · simpa only [P,from_list,from_infer_t,from_infer_t_infer_t_infer_t,encodeList] using app _ _ rfl
      · exact uv _ rfl
      · exact cons _ _ rfl
  have stepQ : (∀ s its k, (its = [] → P s [] k) ∧ (∀ v0 v1, its = v0::v1 → (∀ v0', v0 = Infer_Tvar_db v0' → Q s v1 (DBk v0'::k)) ∧ (∀ v0' v1', v0 = Infer_Tapp v0' v1' → Q s v0' (CONSk v1 v1'::k)) ∧ ∀ v0', v0 = Infer_Tuvar v0' → tcvwalk_pre s v0' ∧ ∀ v, v = tcvwalk s v0' → (∀ v0, v = Infer_Tvar_db v0 → Q s v1 (DBk v0::k)) ∧ (∀ v0 v1', v = Infer_Tapp v0 v1' → Q s v0 (CONSk v1 v1'::k)) ∧ ∀ v0, v = Infer_Tuvar v0 → Q s v1 (UVk v0::k)) → Q s its k) := by
    rintro m l c ⟨nil,ih⟩
    unfold Q
    rw [tcwalkstarwl_thm.2, cv_tcwalkstar_p1, tailStep]
    cases l with
    | nil =>
      simp [TAILCALL,run_tcwalkstar_p2,from_list,cv_ispair,c2b]
      exact nil rfl
    | cons t l =>
      obtain ⟨db,app,uv⟩ := ih _ _ rfl
      cases t <;> simp [TAILCALL,run_tcwalkstar_p2,from_list,from_infer_t,from_infer_t_infer_t_infer_t,
        cv_ispair,cv_fst,cv_snd,cv_lt,c2b,encodeList]
      · exact db _ rfl
      · exact app _ _ rfl
      · rename_i n
        obtain ⟨pre,cont⟩ := uv n rfl
        obtain ⟨d,a,u⟩ := cont _ rfl
        rw [← encodeVar _ _ pre]
        cases e : tcvwalk m n <;> simp [from_infer_t,from_infer_t_infer_t_infer_t,
          cv_ispair,cv_fst,cv_snd,cv_lt,c2b,encodeList]
        · exact d _ e
        · exact a _ _ e
        · exact u _ e
  exact ⟨fun h => h P Q stepP stepQ, fun h => h P Q stepP stepQ⟩

theorem encodeStar (s : spt infer_t) (it : infer_t) (hw : cwfs s) :
    from_infer_t (cwalkstar s it) =
    cv_cwalkstar (from_sptree_sptree_spt from_infer_t s) (from_infer_t it) := by
  have h := (encodePhases s [it] []).2 (tcwalkstar_pre s [it] [] hw).1
  unfold tcwalkstar_p1 at h
  rw [← tcwalkstarwl_correct0 _ _ _ _ hw, ← dfkcwalkstarl_removed] at h
  exact congrArg cv_fst h

set_option maxHeartbeats 3000000 in
theorem encodeUnify (s : spt infer_t) (wl : kcunifkont) (h : tcunify_pre s wl) :
    from_option (from_sptree_sptree_spt from_infer_t) (tcunify s wl) =
    cv_tcunify (from_sptree_sptree_spt from_infer_t s)
      (from_list (from_pair (from_list from_infer_t) (from_list from_infer_t)) wl) := by
  apply h (fun m l => from_option (from_sptree_sptree_spt from_infer_t) (tcunify m l) =
    cv_tcunify (from_sptree_sptree_spt from_infer_t m)
      (from_list (from_pair (from_list from_infer_t) (from_list from_infer_t)) l))
  intro m l ih
  rw [tcunify_thm, cv_tcunify, tailStep]
  cases l with
  | nil => simp [TAILCALL,run_tcunify,from_list,cv_ispair,c2b,from_option]
  | cons p l =>
    obtain ⟨xs,ys⟩ := p
    obtain ⟨nil,cons⟩ := ih _ _ rfl _ _ rfl
    cases xs <;> cases ys <;>
      simp only [TAILCALL,run_tcunify,from_list,from_pair,cv_fst,cv_snd,MCUPartB.cPair,
        MCUPartB.cNum,if_true,if_false,Sum.elim_inr,Sum.elim_inl,id_eq,from_option.eq_1,from_option.eq_2]
    · exact nil rfl rfl
    rename_i x xs y ys
    obtain ⟨hx,ix⟩ := cons _ _ rfl _ _ rfl
    obtain ⟨db,app,uv⟩ := ix _ rfl
    rw [← encodeWalk _ _ hx]
    cases ex : tcwalk m x with
    | Infer_Tvar_db i =>
      obtain ⟨hy,iy⟩ := db i ex
      obtain ⟨d,u⟩ := iy _ rfl
      rw [← encodeWalk _ _ hy]
      cases ey : tcwalk m y <;>
        simp [from_infer_t,from_infer_t_infer_t_infer_t,encodeList,cv_fst,cv_snd,cv_ispair,
          cv_lt,cv_eq,MCUPartB.cB,MCUPartB.cN,from_option.eq_1]
      · split
        · rename_i he
          exact d _ ey he
        · rfl
      · have eq := u _ ey
        unfold cv_tcunify at eq
        rw [← MCUPartB.cvInsert] at eq
        simpa only [from_list,from_pair,from_infer_t,from_infer_t_infer_t_infer_t,encodeList] using eq
    | Infer_Tapp ts i =>
      obtain ⟨hy,iy⟩ := app ts i ex
      obtain ⟨a,u⟩ := iy _ rfl
      rw [← encodeWalk _ _ hy]
      cases ey : tcwalk m y <;>
        simp [from_infer_t,from_infer_t_infer_t_infer_t,encodeList,cv_fst,cv_snd,cv_ispair,
          cv_lt,cv_eq,MCUPartB.cB,MCUPartB.cN,from_option.eq_1]
      · split
        · rename_i he
          exact a _ _ ey he
        · rfl
      · obtain ⟨ho,go⟩ := u _ ey
        have e := encodeOccurs _ _ _ ho
        simp only [from_list] at e
        rw [← e, MCUPartB.cB]
        split
        · rfl
        · rename_i hn
          have eq := go hn
          unfold cv_tcunify at eq
          rw [← MCUPartB.cvInsert] at eq
          simpa only [from_list,from_pair,from_infer_t,from_infer_t_infer_t_infer_t,encodeList] using eq
    | Infer_Tuvar i =>
      obtain ⟨hy,iy⟩ := uv i ex
      obtain ⟨d,a,u⟩ := iy _ rfl
      rw [← encodeWalk _ _ hy]
      cases ey : tcwalk m y <;>
        simp [from_infer_t,from_infer_t_infer_t_infer_t,encodeList,cv_fst,cv_snd,cv_ispair,
          cv_lt,cv_eq,MCUPartB.cB,MCUPartB.cN,from_option.eq_1]
      · have eq := d _ ey
        unfold cv_tcunify at eq
        rw [← MCUPartB.cvInsert] at eq
        simpa only [from_list,from_pair,from_infer_t,from_infer_t_infer_t_infer_t,encodeList] using eq
      · obtain ⟨ho,go⟩ := a _ _ ey
        have e := encodeOccurs _ _ _ ho
        simp only [from_list] at e
        rw [← e, MCUPartB.cB]
        split
        · rfl
        · rename_i hn
          have eq := go hn
          unfold cv_tcunify at eq
          rw [← MCUPartB.cvInsert] at eq
          simpa only [from_list,from_pair,from_infer_t,from_infer_t_infer_t_infer_t,encodeList] using eq
      · obtain ⟨same,diff⟩ := u _ ey
        split
        · exact same (by assumption)
        · rename_i hn
          have eq := diff hn
          unfold cv_tcunify at eq
          rw [← MCUPartB.cvInsert] at eq
          exact eq

theorem encodeCunify (s : spt infer_t) (t u : infer_t) (hw : cwfs s) :
    from_option (from_sptree_sptree_spt from_infer_t) (cunify s t u) =
    cv_cunify (from_sptree_sptree_spt from_infer_t s) (from_infer_t t) (from_infer_t u) := by
  rw [tcunify_correct _ _ _ hw]
  exact encodeUnify _ _ (tcunify_pre_theorem _ _ hw)

theorem fromMapEq (m : fmap Nat infer_t) : fromAList (fmap_to_alist m) = fmsp.fm2sp m := by
  have wf : sptree.wf (fromAList (fmap_to_alist m)) := by
    generalize fmap_to_alist m = l
    induction l with
    | nil => trivial
    | cons a l ih => exact Aux.M3PartA.wf_insert _ _ _ ih
  exact (Aux.M3PartA.fm2sp_sp2fm wf).symm.trans (congrArg fmsp.fm2sp (mapRoundtrip m))




end Aux.M8PartB

namespace unify_cv
open HOL unify infer_t basis_cv fmsp sptree

theorem cv_rep_t_unify (s : fmap Nat infer_t) (t1 t2 : infer_t) :
    t_wfs s →
      from_option (from_fmap from_infer_t) (t_unify s t1 t2) =
      cv_cunify (from_fmap from_infer_t s) (from_infer_t t1) (from_infer_t t2) := by
  intro hw
  refine Eq.trans ?_ (Aux.M8PartB.encodeCunify _ t1 t2 (t_wfs_IMP_cwfs s hw))
  unfold t_unify cunify rmfmap.sunify
  rw [to_encode_infer_t_o_f]
  cases unifDef.unify (o_f encode_infer_t s) (encode_infer_t t1) (encode_infer_t t2) with
  | none => rfl
  | some m =>
    simp only [Option.map_some, from_option, from_fmap, Aux.M8PartB.fromMapEq]
    have wf := (Aux.M3PartA.wf_map decode_infer_t _).mpr (Aux.M3PartA.fm2sp_spec m).1
    rw [← Aux.M3PartA.fm2sp_sp2fm wf, sp2fm_map, Aux.M3PartA.sp2fm_fm2sp]

/- HOL4: t_wfs s ⇒
  from_infer_t (t_walkstar s t) =
  cv_cwalkstar (from_fmap from_infer_t s) (from_infer_t t) -/
theorem cv_rep_t_walkstar (s : fmap Nat infer_t) (t : infer_t) :
    t_wfs s →
      from_infer_t (t_walkstar s t) =
      cv_cwalkstar (from_fmap from_infer_t s) (from_infer_t t) := by
  intro hw
  simpa only [cwalkstar, t_walkstar, Aux.M8PartB.mapRoundtrip, from_fmap] using
    Aux.M8PartB.encodeStar _ t (t_wfs_IMP_cwfs s hw)

/- HOL4: cunify_pre s t1 t2 ⇒
from_option (from_sptree_sptree_spt from_infer_t_infer_t_infer_t) (cunify s t1 t2) =
cv_cunify (from_sptree_sptree_spt from_infer_t_infer_t_infer_t s) (from_infer_t_infer_t_infer_t t1)
  (from_infer_t_infer_t_infer_t t2) -/
theorem cv_cunify_thm (s : spt infer_t) (t1 t2 : infer_t) :
    cunify_pre s t1 t2 →
    from_option (from_sptree_sptree_spt from_infer_t_infer_t_infer_t) (cunify s t1 t2) =
    cv_cunify (from_sptree_sptree_spt from_infer_t_infer_t_infer_t s) (from_infer_t_infer_t_infer_t t1)
      (from_infer_t_infer_t_infer_t t2) := by
  rintro ⟨h⟩
  exact Aux.M8PartB.encodeCunify _ _ _ h.1

/- HOL4: cwalkstar_pre s it ⇒
from_infer_t_infer_t_infer_t (cwalkstar s it) =
cv_cwalkstar (from_sptree_sptree_spt from_infer_t_infer_t_infer_t s) (from_infer_t_infer_t_infer_t it) -/
theorem cv_cwalkstar_thm (s : spt infer_t) (it : infer_t) :
    cwalkstar_pre s it →
    from_infer_t_infer_t_infer_t (cwalkstar s it) =
    cv_cwalkstar (from_sptree_sptree_spt from_infer_t_infer_t_infer_t s) (from_infer_t_infer_t_infer_t it) := by
  rintro ⟨h⟩
  exact Aux.M8PartB.encodeStar s it h.1

/- HOL4: tcocwl_pre s n is ⇒
b2c (tcocwl s n is) =
cv_tcocwl (from_sptree_sptree_spt from_infer_t_infer_t_infer_t s) (cv$Num n)
  (from_list (from_list from_infer_t_infer_t_infer_t) is) -/
theorem cv_tcocwl_thm (s : spt infer_t) (n : Nat) (is : kcockont) :
    tcocwl_pre s n is →
    b2c (tcocwl s n is) =
    cv_tcocwl (from_sptree_sptree_spt from_infer_t_infer_t_infer_t s) (cv.Num n)
      (from_list (from_list from_infer_t_infer_t_infer_t) is) := by
  exact Aux.M8PartB.encodeOccurs s n is

/- HOL4: tcunify_pre s wl ⇒
from_option (from_sptree_sptree_spt from_infer_t_infer_t_infer_t) (tcunify s wl) =
cv_tcunify (from_sptree_sptree_spt from_infer_t_infer_t_infer_t s)
  (from_list (from_pair (from_list from_infer_t_infer_t_infer_t) (from_list from_infer_t_infer_t_infer_t)) wl) -/
theorem cv_tcunify_thm (s : spt infer_t) (wl : kcunifkont) :
    tcunify_pre s wl →
    from_option (from_sptree_sptree_spt from_infer_t_infer_t_infer_t) (tcunify s wl) =
    cv_tcunify (from_sptree_sptree_spt from_infer_t_infer_t_infer_t s)
      (from_list (from_pair (from_list from_infer_t_infer_t_infer_t) (from_list from_infer_t_infer_t_infer_t)) wl) := by
  exact Aux.M8PartB.encodeUnify s wl

/- HOL4: tcvwalk_pre s n ⇒
from_infer_t_infer_t_infer_t (tcvwalk s n) =
cv_tcvwalk (from_sptree_sptree_spt from_infer_t_infer_t_infer_t s) (cv$Num n) -/
theorem cv_tcvwalk_thm (s : spt infer_t) (n : Nat) :
    tcvwalk_pre s n →
    from_infer_t_infer_t_infer_t (tcvwalk s n) =
    cv_tcvwalk (from_sptree_sptree_spt from_infer_t_infer_t_infer_t s) (cv.Num n) := by
  exact Aux.M8PartB.encodeVar s n

/- HOL4: tcwalk_pre s it ⇒
from_infer_t_infer_t_infer_t (tcwalk s it) =
cv_tcwalk (from_sptree_sptree_spt from_infer_t_infer_t_infer_t s) (from_infer_t_infer_t_infer_t it) -/
theorem cv_tcwalk_thm (s : spt infer_t) (it : infer_t) :
    tcwalk_pre s it →
    from_infer_t_infer_t_infer_t (tcwalk s it) =
    cv_tcwalk (from_sptree_sptree_spt from_infer_t_infer_t_infer_t s) (from_infer_t_infer_t_infer_t it) := by
  rintro ⟨h⟩
  cases it <;> simp [tcwalk,cv_tcwalk,from_infer_t_infer_t_infer_t,
    cv_if,cv_lt,cv_fst,cv_snd,cv_ispair,c2b]
  exact cv_tcvwalk_thm s _ (h _ rfl)

/- HOL4: (tcwalkstar_p2_pre s its k ⇒
 from_list from_infer_t_infer_t_infer_t (tcwalkstar_p2 s its k) =
 cv_tcwalkstar_p2 (from_sptree_sptree_spt from_infer_t_infer_t_infer_t s) (from_list from_infer_t_infer_t_infer_t its)
   (from_list from_unify_unify_kclkont k)) ∧
(tcwalkstar_p1_pre s its k ⇒
 from_list from_infer_t_infer_t_infer_t (tcwalkstar_p1 s its k) =
 cv_tcwalkstar_p1 (from_sptree_sptree_spt from_infer_t_infer_t_infer_t s) (from_list from_infer_t_infer_t_infer_t its)
   (from_list from_unify_unify_kclkont k)) -/
theorem cv_tcwalkstar_p2_thm (s : spt infer_t) (its : List infer_t) (k : List kclkont) :
    (tcwalkstar_p2_pre s its k →
     from_list from_infer_t_infer_t_infer_t (tcwalkstar_p2 s its k) =
     cv_tcwalkstar_p2 (from_sptree_sptree_spt from_infer_t_infer_t_infer_t s) (from_list from_infer_t_infer_t_infer_t its)
       (from_list from_unify_unify_kclkont k)) ∧
    (tcwalkstar_p1_pre s its k →
     from_list from_infer_t_infer_t_infer_t (tcwalkstar_p1 s its k) =
     cv_tcwalkstar_p1 (from_sptree_sptree_spt from_infer_t_infer_t_infer_t s) (from_list from_infer_t_infer_t_infer_t its)
       (from_list from_unify_unify_kclkont k)) := by
  exact Aux.M8PartB.encodePhases s its k

end unify_cv
