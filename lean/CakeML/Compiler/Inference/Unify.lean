import CakeML.Compiler.Inference.InferT
import CakeML.Aux.M3PartA.Unification
import CakeML.Aux.M3PartA.BagTermination
import CakeML.Aux.M3PartA.UnificationModels
import CakeML.Prelude.Unification
import CakeML.Prelude.TypeDefinition
import CakeML.Prelude.Transfer

noncomputable section
open Classical
namespace unify
open HOL

/- HOL4: atom
  = TC_tag type_ident
  | DB_tag num
  | Tapp_tag
  | Null_tag -/
inductive atom where
  | TC_tag (tc : typeSystem.type_ident)
  | DB_tag (n : Nat)
  | Tapp_tag
  | Null_tag
  deriving Inhabited

export atom (TC_tag DB_tag Tapp_tag Null_tag)

/- HOL4: (∀a. atom_ABS (atom_REP a) = a) ∧ ∀r. (λx. T) r ⇔ atom_REP (atom_ABS r) = r -/
opaque atom_bij : HOL.Aux.DatatypeBijection (Sum typeSystem.type_ident (Sum Nat (Sum Unit Unit))) atom := {
  abs := fun
    | .inl n => .TC_tag n
    | .inr (.inl n) => .DB_tag n
    | .inr (.inr (.inl ())) => .Tapp_tag
    | .inr (.inr (.inr ())) => .Null_tag
  rep := fun
    | .TC_tag n => .inl n
    | .DB_tag n => .inr (.inl n)
    | .Tapp_tag => .inr (.inr (.inl ()))
    | .Null_tag => .inr (.inr (.inr ()))
  abs_rep := by intro x; cases x <;> rfl
  rep_abs := by rintro (n | n | u | u) <;> rfl
}

/- HOL4: atom_ABS (atom_REP a) = a -/
def atom_ABS := atom_bij.abs
/- HOL4: atom_REP (atom_ABS r) = r -/
def atom_REP := atom_bij.rep
/- HOL4: atom_CONS = atom_ABS -/
abbrev atom_CONS := atom_ABS

/- HOL4: (encode_infer_t (Infer_Tvar_db n) =
  Const (DB_tag n)) ∧
(encode_infer_t (Infer_Tapp ts tc) =
  Pair (Const Tapp_tag) (Pair (Const (TC_tag tc)) (encode_infer_ts ts))) ∧
(encode_infer_t (Infer_Tuvar n) =
  Var n) ∧
(encode_infer_ts [] =
  Const Null_tag) ∧
(encode_infer_ts (t::ts) =
  Pair (encode_infer_t t) (encode_infer_ts ts)) -/
mutual
def encode_infer_t : infer_t.infer_t → term.term atom
  | .Infer_Tvar_db n => .Const (.DB_tag n)
  | .Infer_Tapp ts tc => .Pair (.Const .Tapp_tag) (.Pair (.Const (.TC_tag tc)) (encode_infer_ts ts))
  | .Infer_Tuvar n => .Var n

def encode_infer_ts : List infer_t.infer_t → term.term atom
  | [] => .Const .Null_tag
  | t :: ts => .Pair (encode_infer_t t) (encode_infer_ts ts)
end

/- HOL4: (decode_infer_t (Var n) =
  Infer_Tuvar n) ∧
(decode_infer_t (Const (DB_tag n)) =
  Infer_Tvar_db n) ∧
(decode_infer_t (Pair (Const Tapp_tag) (Pair (Const (TC_tag tc)) s)) =
  Infer_Tapp (decode_infer_ts s) tc) ∧
(decode_infer_t _ = Infer_Tuvar 5) ∧
(decode_infer_ts (Const Null_tag) =
  []) ∧
(decode_infer_ts (Pair s1 s2) =
  decode_infer_t s1 :: decode_infer_ts s2) ∧
(decode_infer_ts _ = []) -/
mutual
def decode_infer_t : term.term atom → infer_t.infer_t
  | .Var n => .Infer_Tuvar n
  | .Const (.DB_tag n) => .Infer_Tvar_db n
  | .Pair (.Const .Tapp_tag) (.Pair (.Const (.TC_tag k)) s) => .Infer_Tapp (decode_infer_ts s) k
  | _ => .Infer_Tuvar 5

def decode_infer_ts : term.term atom → List infer_t.infer_t
  | .Pair l r => decode_infer_t l :: decode_infer_ts r
  | _ => []
end

/- HOL4: RKC rkt ct ⇔ encode_infer_t ct = rkt -/
def RKC (rkt : term.term atom) (ct : infer_t.infer_t) := encode_infer_t ct = rkt

/- HOL4: substR fm sp ⇔ wfs fm ∧ wf sp /\ fm = encode_infer_t o_f sp2fm sp -/
def substR (fm : subst.subst atom) (sp : spt infer_t.infer_t) :=
  subst.wfs fm ∧ sptree.wf sp ∧ fm = o_f encode_infer_t (fmsp.sp2fm sp)

/- HOL4: cwfs s <=> swfs (map encode_infer_t s) /\ wf s -/
def cwfs (s : spt infer_t.infer_t) := rmfmap.swfs (sptree.map encode_infer_t s) ∧ sptree.wf s

/- HOL4: cvwalk s n = decode_infer_t (svwalk (map encode_infer_t s) n) -/
def cvwalk (s : spt infer_t.infer_t) (n : Nat) :=
  decode_infer_t (rmfmap.svwalk (sptree.map encode_infer_t s) n)

/- HOL4: cwalk s it = decode_infer_t $ swalk (map encode_infer_t s) (encode_infer_t it) -/
def cwalk (s : spt infer_t.infer_t) (t : infer_t.infer_t) :=
  decode_infer_t (rmfmap.swalk (sptree.map encode_infer_t s) (encode_infer_t t))

/- HOL4: coc s it n = soc (map encode_infer_t s) (encode_infer_t it) n -/
def coc (s : spt infer_t.infer_t) (t : infer_t.infer_t) :=
  rmfmap.soc (sptree.map encode_infer_t s) (encode_infer_t t)

/- HOL4: t_vars t = vars (encode_infer_t t) -/
def t_vars (t : infer_t.infer_t) := term.vars (encode_infer_t t)

/- HOL4: cunify s t1 t2 = OPTION_MAP (map decode_infer_t)
                              (sunify (map encode_infer_t s) (encode_infer_t t1)
                                      (encode_infer_t t2)) -/
def cunify (s : spt infer_t.infer_t) (l r : infer_t.infer_t) :=
  (rmfmap.sunify (sptree.map encode_infer_t s) (encode_infer_t l) (encode_infer_t r)).map
    (sptree.map decode_infer_t)

/- HOL4: cunifyl s ts1 ts2 =
    OPTION_MAP (map decode_infer_t)
               (sunify (map encode_infer_t s)
                       (encode_infer_ts ts1)
                       (encode_infer_ts ts2)) -/
def cunifyl (s : spt infer_t.infer_t) (ts us : List infer_t.infer_t) :=
  (rmfmap.sunify (sptree.map encode_infer_t s) (encode_infer_ts ts) (encode_infer_ts us)).map
    (sptree.map decode_infer_t)

/- HOL4: (capply_subst s (Infer_Tuvar n) = case lookup n s of
                                      NONE => Infer_Tuvar n
                                    | SOME it => it) ∧
  (capply_subst s (Infer_Tapp ts tc) = Infer_Tapp (MAP(capply_subst s) ts) tc) ∧
  (capply_subst s (Infer_Tvar_db n) = Infer_Tvar_db n) -/
def capply_subst (s : spt infer_t.infer_t) : infer_t.infer_t → infer_t.infer_t
  | .Infer_Tuvar n => (sptree.lookup n s).getD (.Infer_Tuvar n)
  | .Infer_Tapp ts tc => .Infer_Tapp (ts.map (capply_subst s)) tc
  | .Infer_Tvar_db n => .Infer_Tvar_db n
decreasing_by all_goals hol_decr

/- HOL4: cwalkstar s it =
  decode_infer_t (walkstar (encode_infer_t o_f sp2fm s) (encode_infer_t it)) -/
def cwalkstar (s : spt infer_t.infer_t) (t : infer_t.infer_t) :=
  decode_infer_t (walkstar.walkstar (o_f encode_infer_t (fmsp.sp2fm s)) (encode_infer_t t))

/- HOL4: ∀s. cvwalk_code s =
      (λn.
         case lookup n s of
           NONE => INR (Infer_Tuvar n)
         | SOME (Infer_Tvar_db v9) => INR (Infer_Tvar_db v9)
         | SOME (Infer_Tapp l n) => INR (Infer_Tapp l n)
         | SOME (Infer_Tuvar u) => INL u) -/
def cvwalk_code (s : spt infer_t.infer_t) (n : Nat) : Sum Nat infer_t.infer_t :=
  match sptree.lookup n s with
  | none => .inr (.Infer_Tuvar n)
  | some (.Infer_Tuvar v) => .inl v
  | some it => .inr it

/- HOL4: cvwalkR σ = λv v0. vR (encode_infer_t o_f sp2fm σ) v v0 -/
def cvwalkR (s : spt infer_t.infer_t) := subst.vR (o_f encode_infer_t (fmsp.sp2fm s))

/- HOL4: tcvwalk s n = TAILREC (cvwalk_code s) n -/
def tcvwalk (s : spt infer_t.infer_t) := TAILREC (cvwalk_code s)

/- HOL4: tcwalk s it = case it of
                  Infer_Tvar_db c => Infer_Tvar_db c
                | Infer_Tapp l n => Infer_Tapp l n
                | Infer_Tuvar v => tcvwalk s v -/
def tcwalk (s : spt infer_t.infer_t) : infer_t.infer_t → infer_t.infer_t
  | .Infer_Tuvar v => tcvwalk s v
  | t => t

/- HOL4: (cocl s [] n ⇔ F) ∧
  (cocl s (i::is) n ⇔ coc s i n ∨ cocl s is n) -/
def cocl (s : spt infer_t.infer_t) : List infer_t.infer_t → Nat → Prop
  | [], _ => False
  | i :: ts, n => coc s i n ∨ cocl s ts n

/- HOL4: kcoc s it n k = cwc (coc s it n) k -/
def kcoc (s : spt infer_t.infer_t) (it : infer_t.infer_t) (n : Nat) (k : Prop → α) :=
  cps.cwc (coc s it n) k

/- HOL4: kcocl s its n k = cwc (cocl s its n) k -/
def kcocl (s : spt infer_t.infer_t) (ts : List infer_t.infer_t) (n : Nat) (k : Prop → α) :=
  cps.cwc (cocl s ts n) k

/- HOL4: Type kcockont = “:infer_t list list” -/
abbrev kcockont := List (List infer_t.infer_t)

/- HOL4: apply_kcockont s n [] b = b ∧
  apply_kcockont s n (ts :: rest) b =
  if b then apply_kcockont s n rest T
  else kcocl s ts n (apply_kcockont s n rest) -/
def apply_kcockont (s : spt infer_t.infer_t) (n : Nat) : kcockont → Prop → Prop
  | [], b => b
  | ts :: rest, b => if b then apply_kcockont s n rest True else kcocl s ts n (apply_kcockont s n rest)

/- HOL4: dfkcoc s t n k = kcoc s t n (apply_kcockont s n k) -/
def dfkcoc (s : spt infer_t.infer_t) (t : infer_t.infer_t) (n : Nat) (k : kcockont) :=
  kcoc s t n (apply_kcockont s n k)

/- HOL4: dfkcocl s ts n k = kcocl s ts n (apply_kcockont s n k) -/
def dfkcocl (s : spt infer_t.infer_t) (ts : List infer_t.infer_t) (n : Nat) (k : kcockont) :=
  kcocl s ts n (apply_kcockont s n k)

/- HOL4: Overload kcocwl0 = “apply_kcockont” -/
abbrev kcocwl0 := apply_kcockont

/- HOL4: kcocwl s n ts = kcocwl0 s n ts F -/
def kcocwl (s : spt infer_t.infer_t) (n : Nat) (ts : kcockont) := kcocwl0 s n ts False

/- HOL4: ∀s n.
    kcocwl_code s n =
    (λv.
       case v of
         [] => INR F
       | []::v2 => INL v2
       | (h::t)::v2 =>
         case tcwalk s h of
           Infer_Tvar_db c => INL (t::v2)
         | Infer_Tapp l n' => INL (l::t::v2) -/
def kcocwl_code (s : spt infer_t.infer_t) (n : Nat) : kcockont → Sum kcockont Prop
  | [] => .inr False
  | [] :: rest => .inl rest
  | (h :: t) :: rest =>
    match tcwalk s h with
    | .Infer_Tvar_db _ => .inl (t :: rest)
    | .Infer_Tapp l _ => .inl (l :: t :: rest)
    | .Infer_Tuvar v => if n = v then .inr True else .inl (t :: rest)

/- HOL4: kcocwlR (s : infer_t num_map) (n:num) =
  inv_image (mlt1 (walkstarR (sp2fm (map encode_infer_t s))) LEX $<)
            (λts:infer_t list list.
               (BAG_OF_LIST (MAP encode_infer_t $ FLAT ts), LENGTH ts)) -/
def kcocwlR (s : spt infer_t.infer_t) (_n : Nat) : kcockont → kcockont → Prop :=
  inv_image (LEX (mlt1 (walkstar.walkstarR (fmsp.sp2fm (sptree.map encode_infer_t s)))) (· < ·))
    (fun ts => (BAG_OF_LIST (ts.flatten.map encode_infer_t), ts.length))

/- HOL4: subterm = TC (λa b. (∃t. b = Pair a t) ∨ (∃t. b = Pair t a)) -/
def subterm {α : Type} : term.term α → term.term α → Prop :=
  TC (fun a b => (∃ t, b = .Pair a t) ∨ (∃ t, b = .Pair t a))

/- HOL4: tcocwl s n is = TAILREC (kcocwl_code s n) is -/
def tcocwl (s : spt infer_t.infer_t) (n : Nat) := TAILREC (kcocwl_code s n)

/- HOL4: cwalkstarl s [] = [] ∧
  cwalkstarl s (it::its) = cwalkstar s it :: cwalkstarl s its -/
def cwalkstarl (s : spt infer_t.infer_t) : List infer_t.infer_t → List infer_t.infer_t
  | [] => []
  | t :: ts => cwalkstar s t :: cwalkstarl s ts

/- HOL4: kcwalkstar s it k = cwc (cwalkstar s it) k -/
def kcwalkstar (s : spt infer_t.infer_t) (it : infer_t.infer_t) (k : infer_t.infer_t → α) :=
  cps.cwc (cwalkstar s it) k

/- HOL4: kcwalkstarl s its k = cwc (cwalkstarl s its) k -/
def kcwalkstarl (s : spt infer_t.infer_t) (ts : List infer_t.infer_t) (k : List infer_t.infer_t → α) :=
  cps.cwc (cwalkstarl s ts) k

/- HOL4: kclkont = DBk num | APPk (infer_t list) num | UVk num
          | CONSk (infer_t list) num -/
inductive kclkont where
  | DBk (n : Nat)
  | APPk (ts : List infer_t.infer_t) (n : Nat)
  | UVk (n : Nat)
  | CONSk (ts : List infer_t.infer_t) (n : Nat)
  deriving Inhabited

export kclkont (DBk APPk UVk CONSk)

/- HOL4: (∀a. kclkont_ABS (kclkont_REP a) = a) ∧ ∀r. (λx. T) r ⇔ kclkont_REP (kclkont_ABS r) = r -/
opaque kclkont_bij : HOL.Aux.DatatypeBijection
    (Sum Nat (Sum (List infer_t.infer_t × Nat) (Sum Nat (List infer_t.infer_t × Nat)))) kclkont := {
  abs := fun
    | .inl n => .DBk n
    | .inr (.inl (ts, n)) => .APPk ts n
    | .inr (.inr (.inl n)) => .UVk n
    | .inr (.inr (.inr (ts, n))) => .CONSk ts n
  rep := fun
    | .DBk n => .inl n
    | .APPk ts n => .inr (.inl (ts, n))
    | .UVk n => .inr (.inr (.inl n))
    | .CONSk ts n => .inr (.inr (.inr (ts, n)))
  abs_rep := by intro x; cases x <;> rfl
  rep_abs := by rintro (n | ⟨ts,n⟩ | n | ⟨ts,n⟩) <;> rfl
}

/- HOL4: kclkont_ABS (kclkont_REP a) = a -/
def kclkont_ABS := kclkont_bij.abs
/- HOL4: kclkont_REP (kclkont_ABS r) = r -/
def kclkont_REP := kclkont_bij.rep
/- HOL4: kclkont_CONS = kclkont_ABS -/
abbrev kclkont_CONS := kclkont_ABS

/- HOL4: apply_kclkont s [] its = its ∧
  apply_kclkont s (DBk n::k) its = apply_kclkont s k (Infer_Tvar_db n :: its) ∧
  apply_kclkont s (APPk aits n :: k) its =
    apply_kclkont s k (Infer_Tapp aits n :: its) ∧
  apply_kclkont s (UVk n::k) its = apply_kclkont s k (Infer_Tuvar n :: its) ∧
  apply_kclkont s (CONSk cits n :: k) its =
  kcwalkstarl s cits (λxk'. apply_kclkont s k (Infer_Tapp its n::xk')) -/
def apply_kclkont (s : spt infer_t.infer_t) : List kclkont → List infer_t.infer_t → List infer_t.infer_t
  | [], ts => ts
  | .DBk n :: k, ts => apply_kclkont s k (.Infer_Tvar_db n :: ts)
  | .APPk args n :: k, ts => apply_kclkont s k (.Infer_Tapp args n :: ts)
  | .UVk n :: k, ts => apply_kclkont s k (.Infer_Tuvar n :: ts)
  | .CONSk tail n :: k, ts => kcwalkstarl s tail (fun rest => apply_kclkont s k (.Infer_Tapp ts n :: rest))

/- HOL4: dfkcwalkstarl s t k = kcwalkstarl s t (apply_kclkont s k) -/
def dfkcwalkstarl (s : spt infer_t.infer_t) (ts : List infer_t.infer_t) (k : List kclkont) :=
  kcwalkstarl s ts (apply_kclkont s k)

/- HOL4: kcwalkstarwl s T t k = apply_kclkont s k t ∧
  kcwalkstarwl s F t k = dfkcwalkstarl s t k -/
def kcwalkstarwl (s : spt infer_t.infer_t) (v : Prop) (ts : List infer_t.infer_t) (k : List kclkont) :=
  if v then apply_kclkont s k ts else dfkcwalkstarl s ts k

/- HOL4: star_kwork [] = EMPTY_BAG ∧
  star_kwork (CONSk its n :: ks) = BAG_UNION (BAG_OF_LIST its) (star_kwork ks) ∧
  star_kwork (_ :: ks) = star_kwork ks -/
def star_kwork : List kclkont → bag infer_t.infer_t
  | [] => EMPTY_BAG
  | .CONSk ts _ :: ks => BAG_UNION (BAG_OF_LIST ts) (star_kwork ks)
  | _ :: ks => star_kwork ks

/- HOL4: star_workbag v its k =
  if v then star_kwork k
  else BAG_UNION (BAG_OF_LIST its) (star_kwork k) -/
def star_workbag (v : Prop) (ts : List infer_t.infer_t) (ks : List kclkont) :=
  if v then star_kwork ks else BAG_UNION (BAG_OF_LIST ts) (star_kwork ks)

/- HOL4: isCONSk (CONSk _ _) = T ∧
  isCONSk _ = F -/
def isCONSk : kclkont → Prop
  | .CONSk _ _ => True
  | _ => False

/- HOL4: kcwalkstarwlR s =
  inv_image (mlt (inv_image
                   (walkstarR (encode_infer_t o_f sp2fm s))
                   encode_infer_t) LEX
             $< LEX
             measure (LENGTH o FILTER isCONSk) LEX
             measure (λb. if b then 0 else 1))
            (λ(v,its,k). (star_workbag v its k, LENGTH k, k, v)) -/
def kcwalkstarwlR (s : spt infer_t.infer_t) :
    (Prop × List infer_t.infer_t × List kclkont) → (Prop × List infer_t.infer_t × List kclkont) → Prop :=
  inv_image (LEX (mlt (inv_image (walkstar.walkstarR (o_f encode_infer_t (fmsp.sp2fm s))) encode_infer_t))
    (LEX (· < ·) (LEX (measure (fun k => (FILTER isCONSk k).length))
                      (measure (fun (b : Prop) => if b then 0 else 1)))))
    (fun (v, ts, k) => (star_workbag v ts k, k.length, k, v))

/- HOL4: ∀s. kcwalkstarwl_code s =
      (λ(v,t,k).
         if v then
           case k of
             [] => INR t
           | DBk n::k => INL (T,Infer_Tvar_db n::t,k)
           | APPk aits n'::k => INL (T,Infer_Tapp aits n'::t,k)
           | UVk n''::k => INL (T,Infer_Tuvar n''::t,k)
           | CONSk cits n'³'::k => INL (F,cits,APPk t n'³'::k)
         else
           case t of
             [] => INL (T,[],k)
           | Infer_Tvar_db c::t => INL (F,t,DBk c::k)
           | Infer_Tapp l n::t => INL (F,l,CONSk t n::k)
           | Infer_Tuvar v::t =>
             case tcvwalk s v of
               Infer_Tvar_db c => INL (F,t,DBk c::k)
             | Infer_Tapp l n => INL (F,l,CONSk t n::k)
             | Infer_Tuvar v => INL (F,t,UVk v::k)) -/
def kcwalkstarwl_code (s : spt infer_t.infer_t) (p : Prop × List infer_t.infer_t × List kclkont) :
    Sum (Prop × List infer_t.infer_t × List kclkont) (List infer_t.infer_t) :=
  let (v, t, k) := p
  if v then
    match k with
    | [] => .inr t
    | .DBk n :: rest => .inl (True, .Infer_Tvar_db n :: t, rest)
    | .APPk args n :: rest => .inl (True, .Infer_Tapp args n :: t, rest)
    | .UVk n :: rest => .inl (True, .Infer_Tuvar n :: t, rest)
    | .CONSk tail n :: rest => .inl (False, tail, .APPk t n :: rest)
  else
    match t with
    | [] => .inl (True, [], k)
    | h :: tail =>
      match tcwalk s h with
      | .Infer_Tvar_db c => .inl (False, tail, .DBk c :: k)
      | .Infer_Tapp l n => .inl (False, l, .CONSk tail n :: k)
      | .Infer_Tuvar u => .inl (False, tail, .UVk u :: k)

/- HOL4: tcwalkstarwl s v its k = TAILREC (kcwalkstarwl_code s) (v,its,k) -/
def tcwalkstarwl (s : spt infer_t.infer_t) (v : Prop) (ts : List infer_t.infer_t) (k : List kclkont) :=
  TAILREC (kcwalkstarwl_code s) (v, ts, k)

/- HOL4: tcwalkstar_p1 s its k = tcwalkstarwl s F its k -/
def tcwalkstar_p1 (s : spt infer_t.infer_t) := tcwalkstarwl s False

/- HOL4: tcwalkstar_p2 s its k = tcwalkstarwl s T its k -/
def tcwalkstar_p2 (s : spt infer_t.infer_t) := tcwalkstarwl s True

/- HOL4: kcunifyl s ts us k = cwc (cunifyl s ts us) k -/
def kcunifyl (s : spt infer_t.infer_t) (ts us : List infer_t.infer_t) (k : Option (spt infer_t.infer_t) → α) :=
  cps.cwc (cunifyl s ts us) k

/- HOL4: Type kcunifkont = “:(infer_t list # infer_t list) list” -/
abbrev kcunifkont := List (List infer_t.infer_t × List infer_t.infer_t)

/- HOL4: apply_cunifk [] x = x ∧
  apply_cunifk ((ts,us)::k) NONE = apply_cunifk k NONE ∧
  apply_cunifk ((ts,us)::k) (SOME m) = kcunifyl m ts us (apply_cunifk k) -/
def apply_cunifk : kcunifkont → Option (spt infer_t.infer_t) → Option (spt infer_t.infer_t)
  | [], x => x
  | _ :: k, none => apply_cunifk k none
  | (ts, us) :: k, some m => kcunifyl m ts us (apply_cunifk k)

/- HOL4: dfkcunifyl s ts us k = kcunifyl s ts us (apply_cunifk k) -/
def dfkcunifyl (s : spt infer_t.infer_t) (ts us : List infer_t.infer_t) (k : kcunifkont) :=
  kcunifyl s ts us (apply_cunifk k)

/- HOL4: kcunifywl s k = apply_cunifk k (SOME s) -/
def kcunifywl (s : spt infer_t.infer_t) (k : kcunifkont) := apply_cunifk k (some s)

/- HOL4: cunify_code =
  (λ(s,v).
     case v of
       [] => INR (SOME s)
     | ([],[])::v2 => INL (s,v2)
     | ([],h::t)::v2 => INR NONE
     | (h::t,[])::v2 => INR NONE
     | (h::t,h'::t')::v2 =>
       case tcwalk s h of
         Infer_Tvar_db c =>
           (case tcwalk s h' of
              Infer_Tvar_db c' => if c = c' then INL (s,(t,t')::v2) else INR NONE
            | Infer_Tapp l n => INR NONE
            | Infer_Tuvar v => INL (insert v (Infer_Tvar_db c) s,(t,t')::v2))
       | Infer_Tapp l n =>
         (case tcwalk s h' of
            Infer_Tvar_db c => INR NONE
          | Infer_Tapp l' n' => if n = n' then INL (s,(l,l')::(t,t')::v2) else INR NONE
          | Infer_Tuvar v => if tcocwl s v [l] then INR NONE else INL (insert v (Infer_Tapp l n) s,(t,t')::v2))
       | Infer_Tuvar v =>
         case tcwalk s h' of
           Infer_Tvar_db c => INL (insert v (Infer_Tvar_db c) s,(t,t')::v2)
         | Infer_Tapp l n => if tcocwl s v [l] then INR NONE else INL (insert v (Infer_Tapp l n) s,(t,t')::v2)
         | Infer_Tuvar v' => if v = v' then INL (s,(t,t')::v2) else INL (insert v (Infer_Tuvar v') s,(t,t')::v2)) -/
def cunify_code (p : spt infer_t.infer_t × kcunifkont) :
    Sum (spt infer_t.infer_t × kcunifkont) (Option (spt infer_t.infer_t)) :=
  let (s, work) := p
  match work with
  | [] => .inr (some s)
  | ([], []) :: k => .inl (s, k)
  | (h :: t, h' :: t') :: k =>
    let rest := (t, t') :: k
    match tcwalk s h, tcwalk s h' with
    | .Infer_Tvar_db c, .Infer_Tvar_db d => if c = d then .inl (s, rest) else .inr none
    | .Infer_Tapp l n, .Infer_Tapp l' n' => if n = n' then .inl (s, (l, l') :: rest) else .inr none
    | .Infer_Tvar_db c, .Infer_Tuvar v | .Infer_Tuvar v, .Infer_Tvar_db c =>
      .inl (sptree.insert v (.Infer_Tvar_db c) s, rest)
    | .Infer_Tapp l n, .Infer_Tuvar v | .Infer_Tuvar v, .Infer_Tapp l n =>
      if tcocwl s v [l] then .inr none else .inl (sptree.insert v (.Infer_Tapp l n) s, rest)
    | .Infer_Tuvar v, .Infer_Tuvar v' =>
      if v = v' then .inl (s, rest) else .inl (sptree.insert v (.Infer_Tuvar v') s, rest)
    | _, _ => .inr none
  | _ => .inr none

/- HOL4: isvars [] = {} ∧
  isvars (t::ts) = vars (encode_infer_t t) ∪ isvars ts -/
def isvars : List infer_t.infer_t → set Nat
  | [] => EMPTY
  | t :: ts => UNION (term.vars (encode_infer_t t)) (isvars ts)

/- HOL4: cplist_vars [] = {} ∧
  cplist_vars ((ts,us)::rest) = isvars ts ∪ isvars us ∪ cplist_vars rest -/
def cplist_vars : kcunifkont → set Nat
  | [] => EMPTY
  | (ts, us) :: rest => UNION (UNION (isvars ts) (isvars us)) (cplist_vars rest)

/- HOL4: PFLAT [] = EMPTY_BAG ∧
  PFLAT (([],[])::ps) = PFLAT ps ∧
  PFLAT (([], j :: js)::ps) =
    BAG_INSERT (encode_infer_t j) (PFLAT (([],js)::ps)) ∧
  PFLAT ((i::is, js)::ps) =
    BAG_INSERT (encode_infer_t i) (PFLAT ((is,js)::ps)) -/
def PFLAT (ps : kcunifkont) : bag (term.term atom) :=
  ps.foldr (fun (ts, us) acc => BAG_UNION (BAG_OF_LIST ((ts ++ us).map encode_infer_t)) acc) EMPTY_BAG

/- HOL4: kcunifywlR (s : infer_t num_map, wl : (infer_t list # infer_t list) list)
             (s0,wl0) ⇔
    cwfs s ∧ cwfs s0 ∧ sp2fm s0 ⊑ sp2fm s ∧
    [HOL4 proof text removed]
    [HOL4 proof text removed]
    (mlt (walkstarR (sp2fm (map encode_infer_t s))) LEX $<)
         (PFLAT wl, LENGTH wl)
         (PFLAT wl0, LENGTH wl0) -/
def kcunifywlR (p q : spt infer_t.infer_t × kcunifkont) : Prop :=
  let (s, wl) := p
  let (s₀, wl₀) := q
  cwfs s ∧ cwfs s₀ ∧ SUBMAP (fmsp.sp2fm s₀) (fmsp.sp2fm s) ∧
  SUBSET (UNION (subst.substvars (o_f encode_infer_t (fmsp.sp2fm s))) (cplist_vars wl))
         (UNION (subst.substvars (o_f encode_infer_t (fmsp.sp2fm s₀))) (cplist_vars wl₀)) ∧
  LEX (mlt (walkstar.walkstarR (fmsp.sp2fm (sptree.map encode_infer_t s)))) (· < ·)
      (PFLAT wl, wl.length) (PFLAT wl₀, wl₀.length)

/- HOL4: Overload kcuR[local,inferior] = “kcunifywlR” -/
abbrev kcuR := kcunifywlR

/- HOL4: tcunify s wl = TAILREC cunify_code (s,wl) -/
def tcunify (s : spt infer_t.infer_t) (wl : kcunifkont) := TAILREC cunify_code (s, wl)

/- HOL4: t_wfs s = wfs (encode_infer_t o_f s) -/
def t_wfs (s : fmap Nat infer_t.infer_t) := subst.wfs (o_f encode_infer_t s)

/- HOL4: t_vwalk s v = decode_infer_t (vwalk (encode_infer_t o_f s) v) -/
def t_vwalk (s : fmap Nat infer_t.infer_t) (v : Nat) :=
  decode_infer_t (walk.vwalk (o_f encode_infer_t s) v)

/- HOL4: t_walk s t = decode_infer_t (walk (encode_infer_t o_f s) (encode_infer_t t)) -/
def t_walk (s : fmap Nat infer_t.infer_t) (t : infer_t.infer_t) :=
  decode_infer_t (walk.walk (o_f encode_infer_t s) (encode_infer_t t))

/- HOL4: t_oc s t v = oc (encode_infer_t o_f s) (encode_infer_t t) v -/
def t_oc (s : fmap Nat infer_t.infer_t) (t : infer_t.infer_t) := walkstar.oc (o_f encode_infer_t s) (encode_infer_t t)

/- HOL4: t_ext_s_check s v t =
  OPTION_MAP
    ((o_f) decode_infer_t)
    (ext_s_check (encode_infer_t o_f s) v (encode_infer_t t)) -/
def t_ext_s_check (s : fmap Nat infer_t.infer_t) (v : Nat) (t : infer_t.infer_t) :=
  (unifDef.ext_s_check (o_f encode_infer_t s) v (encode_infer_t t)).map (o_f decode_infer_t)

/- HOL4: t_unify s t1 t2 =
  OPTION_MAP
    ((o_f) decode_infer_t)
    (unify (encode_infer_t o_f s) (encode_infer_t t1) (encode_infer_t t2)) -/
def t_unify (s : fmap Nat infer_t.infer_t) (a b : infer_t.infer_t) :=
  (unifDef.unify (o_f encode_infer_t s) (encode_infer_t a) (encode_infer_t b)).map (o_f decode_infer_t)

/- HOL4: (ts_unify s [] [] = SOME s) ∧
(ts_unify s (t1::ts1) (t2::ts2) =
  case t_unify s t1 t2 of
   | NONE => NONE
   | SOME s' => ts_unify s' ts1 ts2) ∧
(ts_unify s _ _ = NONE) -/
def ts_unify (s : fmap Nat infer_t.infer_t) : List infer_t.infer_t → List infer_t.infer_t → Option (fmap Nat infer_t.infer_t)
  | [], [] => some s
  | a :: as', b :: bs => (t_unify s a b).bind (fun s' => ts_unify s' as' bs)
  | _, _ => none

/- HOL4: apply_subst_t s t = decode_infer_t (subst_APPLY (encode_infer_t o_f s) (encode_infer_t t)) -/
def apply_subst_t (s : fmap Nat infer_t.infer_t) (t : infer_t.infer_t) :=
  decode_infer_t (subst.subst_APPLY (o_f encode_infer_t s) (encode_infer_t t))

/- HOL4: t_walkstar s t =
  decode_infer_t (walkstar (encode_infer_t o_f s) (encode_infer_t t)) -/
def t_walkstar (s : fmap Nat infer_t.infer_t) (t : infer_t.infer_t) :=
  decode_infer_t (walkstar.walkstar (o_f encode_infer_t s) (encode_infer_t t))

/- HOL4: t_collapse s =
  decode_infer_t o_f collapse (encode_infer_t o_f s) -/
def t_collapse (s : fmap Nat infer_t.infer_t) := o_f decode_infer_t (collapse.collapse (o_f encode_infer_t s))

/- HOL4: t_vR s = vR (encode_infer_t o_f s) -/
def t_vR (s : fmap κ infer_t.infer_t) := subst.vR (o_f encode_infer_t s)

/- HOL4: t_rangevars s = rangevars (encode_infer_t o_f s) -/
def t_rangevars (s : fmap κ infer_t.infer_t) := subst.rangevars (o_f encode_infer_t s)

/- HOL4: t_compat s s' ⇔
  t_wfs s ∧ t_wfs s' ∧
  !t. t_walkstar s' (t_walkstar s t) = t_walkstar s' t -/
def t_compat (s s' : fmap Nat infer_t.infer_t) :=
  t_wfs s ∧ t_wfs s' ∧ ∀ t, t_walkstar s' (t_walkstar s t) = t_walkstar s' t

/- HOL4: (∀a0. atom_size (TC_tag a0) = 1 + a0) ∧ (∀a0. atom_size (DB_tag a0) = 1 + a0) ∧ atom_size Tapp_tag = 0 ∧
  atom_size Null_tag = 0 -/
def atom_size : atom → Nat
  | .TC_tag n | .DB_tag n => 1 + n
  | .Tapp_tag | .Null_tag => 0

/- HOL4: (∀a0 f f0 v v0. atom_CASE (TC_tag a0) f f0 v v0 = f a0) ∧ (∀a0 f f0 v v0. atom_CASE (DB_tag a0) f f0 v v0 = f0 a0) ∧
  (∀f f0 v v0. atom_CASE Tapp_tag f f0 v v0 = v) ∧ ∀f f0 v v0. atom_CASE Null_tag f f0 v v0 = v0 -/
def atom_CASE (a : atom) (tc db : Nat → α) (app nil : α) := match a with
  | .TC_tag n => tc n
  | .DB_tag n => db n
  | .Tapp_tag => app
  | .Null_tag => nil

/- HOL4: (∀a0. kclkont_size (DBk a0) = 1 + a0) ∧ (∀a0 a1. kclkont_size (APPk a0 a1) = 1 + (list_size infer_t_size a0 + a1)) ∧
  (∀a0. kclkont_size (UVk a0) = 1 + a0) ∧ ∀a0 a1. kclkont_size (CONSk a0 a1) = 1 + (list_size infer_t_size a0 + a1) -/
def kclkont_size : kclkont → Nat
  | .DBk n | .UVk n => 1 + n
  | .APPk ts n | .CONSk ts n => 1 + (list_size infer_t.infer_t_size ts + n)

/- HOL4: (∀a0 f f0 f1 f2. kclkont_CASE (DBk a0) f f0 f1 f2 = f a0) ∧
  (∀a0 a1 f f0 f1 f2. kclkont_CASE (APPk a0 a1) f f0 f1 f2 = f0 a0 a1) ∧
  (∀a0 f f0 f1 f2. kclkont_CASE (UVk a0) f f0 f1 f2 = f1 a0) ∧
  ∀a0 a1 f f0 f1 f2. kclkont_CASE (CONSk a0 a1) f f0 f1 f2 = f2 a0 a1 -/
def kclkont_CASE (k : kclkont) (db : Nat → α) (app : List infer_t.infer_t → Nat → α)
    (uv : Nat → α) (cons : List infer_t.infer_t → Nat → α) := match k with
  | .DBk n => db n
  | .APPk ts n => app ts n
  | .UVk n => uv n
  | .CONSk ts n => cons ts n

/- HOL4: !m. I o_f m = m -/
end unify

namespace Aux.M3PartA
open unify

theorem decode_encode :
    (∀ t, decode_infer_t (encode_infer_t t) = t) ∧ (∀ ts, decode_infer_ts (encode_infer_ts ts) = ts) := by
  constructor
  · apply @infer_t.infer_t.rec (fun t => decode_infer_t (encode_infer_t t) = t)
        (fun ts => decode_infer_ts (encode_infer_ts ts) = ts) <;>
      intros <;> simp_all [encode_infer_t, encode_infer_ts, decode_infer_t, decode_infer_ts]
  · apply @infer_t.infer_t.rec_1 (fun t => decode_infer_t (encode_infer_t t) = t)
        (fun ts => decode_infer_ts (encode_infer_ts ts) = ts) <;>
      intros <;> simp_all [encode_infer_t, encode_infer_ts, decode_infer_t, decode_infer_ts]

open HOL

theorem list_child (s : subst.subst atom) (i : infer_t.infer_t) (ts : List infer_t.infer_t) (hm : MEM i ts) :
    TC (walk_child s) (encode_infer_t i) (encode_infer_ts ts) := by
  induction ts with
  | nil => cases hm
  | cons t ts ih =>
    rw [encode_infer_ts]
    rcases List.mem_cons.mp hm with rfl | ht
    · exact .base _ _ ⟨_,_,rfl,Or.inl rfl⟩
    · exact .step _ _ _ (ih ht) (.base _ _ ⟨_,_,rfl,Or.inr rfl⟩)

theorem subterm_cases {t u : term.term α} (h : subterm t u) :
    ∃ a b, u = .Pair a b ∧ (t = a ∨ t = b ∨ subterm t a ∨ subterm t b) := by
  induction h with
  | base x y h =>
    rcases h with ⟨b,rfl⟩ | ⟨a,rfl⟩
    · exact ⟨_,_,rfl,Or.inl rfl⟩
    · exact ⟨_,_,rfl,Or.inr (Or.inl rfl)⟩
  | step x y z hxy _ _ ih =>
    obtain ⟨a,b,rfl,hy⟩ := ih
    refine ⟨a,b,rfl,Or.inr (Or.inr ?_)⟩
    rcases hy with rfl | rfl | ha | hb
    · exact Or.inl hxy
    · exact Or.inr hxy
    · exact Or.inl (.step _ _ _ hxy ha)
    · exact Or.inr (.step _ _ _ hxy hb)

end Aux.M3PartA

namespace unify
open HOL

theorem I_o_f {α β : Type} :
    ∀ (m : fmap α β), o_f I m = m := by
  intro m
  apply Aux.fmap_ext
  intro x
  cases h : m.look x <;> simp [o_f, h, I]

/- HOL4: (∀it1 it2. encode_infer_t it1 = encode_infer_t it2 ⇔ it1 = it2) ∧
  (∀its1 its2. encode_infer_ts its1 = encode_infer_ts its2 ⇔ its1 = its2) -/
theorem encode_infer_t_11 :
    (∀ it1 it2, encode_infer_t it1 = encode_infer_t it2 ↔ it1 = it2) ∧
      (∀ its1 its2, encode_infer_ts its1 = encode_infer_ts its2 ↔ its1 = its2) := by
  have inv := Aux.M3PartA.decode_encode
  constructor
  · intro x y
    exact ⟨fun h => (inv.1 x).symm.trans ((congrArg decode_infer_t h).trans (inv.1 y)), congrArg _⟩
  · intro x y
    exact ⟨fun h => (inv.2 x).symm.trans ((congrArg decode_infer_ts h).trans (inv.2 y)), congrArg _⟩

/- HOL4: (!t. decode_infer_t (encode_infer_t t) = t) ∧
  (!ts. decode_infer_ts (encode_infer_ts ts) = ts) -/
theorem decode_left_inverse :
    (∀ t, decode_infer_t (encode_infer_t t) = t) ∧ (∀ ts, decode_infer_ts (encode_infer_ts ts) = ts) := by
  exact Aux.M3PartA.decode_encode

/- HOL4: decode_infer_t o encode_infer_t = I -/
theorem decode_left_inverse_I :
    decode_infer_t ∘ encode_infer_t = I := by
  funext t
  exact decode_left_inverse.1 t

/- HOL4: (Var n = encode_infer_t i ⇔ i = Infer_Tuvar n) ∧
  (encode_infer_t i = Var n ⇔ i = Infer_Tuvar n) -/
theorem encode_eq_var (n : Nat) (i : infer_t.infer_t) :
    (term.Var n = encode_infer_t i ↔ i = infer_t.Infer_Tuvar n) ∧
      (encode_infer_t i = term.Var n ↔ i = infer_t.Infer_Tuvar n) := by
  cases i <;> simp [encode_infer_t, eq_comm]

/- HOL4: (!t. (?t'. t = encode_infer_t t') ⇒ (encode_infer_t (decode_infer_t t) = t)) ∧
  (!ts. (?ts'. ts = encode_infer_ts ts') ⇒ (encode_infer_ts (decode_infer_ts ts) = ts)) -/
theorem decode_right_inverse :
    (∀ t, (∃ t', t = encode_infer_t t') → encode_infer_t (decode_infer_t t) = t) ∧
      (∀ ts, (∃ ts', ts = encode_infer_ts ts') → encode_infer_ts (decode_infer_ts ts) = ts) := by
  constructor <;> rintro _ ⟨t, rfl⟩ <;> simp [decode_left_inverse.1, decode_left_inverse.2]

/- HOL4: option_CASE (OPTION_MAP f v) n sf =
  option_CASE v n (sf o f) -/
theorem option_CASE_MAP {α β γ : Type} (f : α → β) (v : Option α) (n : γ) (sf : β → γ) :
    option_CASE (OPTION_MAP f v) n sf = option_CASE v n (sf ∘ f) := by
  cases v <;> rfl

/- HOL4: list_CASE (MAP f l) n cf =
  list_CASE l n (λh t. cf (f h) (MAP f t)) -/
theorem list_CASE_MAP {α β γ : Type} (f : α → β) (l : List α) (n : γ) (cf : β → List β → γ) :
    list_CASE (MAP f l) n cf =
      (match l with
      | [] => n
      | h :: t => cf (f h) (MAP f t)) := by
  cases l <;> rfl

/- HOL4: decode_infer_t (option_CASE v n sf) =
  option_CASE v (decode_infer_t n) (decode_infer_t o sf) -/
theorem decode_option_CASE {α : Type} (v : Option α) (n : term.term atom) (sf : α → term.term atom) :
    decode_infer_t (option_CASE v n sf) = option_CASE v (decode_infer_t n) (decode_infer_t ∘ sf) := by
  cases v <;> rfl

/- HOL4: decode_infer_t (infer_t_CASE it dbf appf uvf) =
  infer_t_CASE it (decode_infer_t o dbf)
                  (λl n. decode_infer_t (appf l n))
                  (decode_infer_t o uvf) -/
theorem decode_infer_t_CASE (it : infer_t.infer_t) (dbf : Nat → term.term atom)
    (appf : List infer_t.infer_t → Nat → term.term atom) (uvf : Nat → term.term atom) :
    decode_infer_t (infer_t.infer_t_CASE it dbf appf uvf) =
      infer_t.infer_t_CASE it (decode_infer_t ∘ dbf) (fun l n => decode_infer_t (appf l n))
        (decode_infer_t ∘ uvf) := by
  cases it <;> rfl

/- HOL4: surj RKC -/
theorem surj_RKC :
    transfer.surj RKC := by
  intro t
  exact ⟨encode_infer_t t, rfl⟩

/- HOL4: (substR |==> (=)) FDOM domain -/
theorem substR_FDOM :
    FUN_REL substR Eq FDOM sptree.domain := by
  rintro fm sp ⟨_, _, rfl⟩
  funext k
  apply propext
  rw [Aux.domain_iff]
  simp only [FDOM, o_f, Aux.M3PartA.sp2fm_look]
  cases sptree.lookup k sp <;> simp

/- HOL4: (substR |==> (=) |==> OPTREL RKC) FLOOKUP (flip lookup) -/
theorem substR_FLOOKUP :
    FUN_REL substR (FUN_REL Eq (OPTREL RKC)) FLOOKUP (HOL.C sptree.lookup) := by
  rintro fm sp ⟨_, _, rfl⟩ k _ rfl
  simp only [FLOOKUP, o_f, C, Aux.M3PartA.sp2fm_look]
  cases sptree.lookup k sp <;> simp [OPTREL, RKC]

/- HOL4: sp2fm (map f sp) = f o_f sp2fm sp -/
theorem sp2fm_map {α β : Type} [Nonempty α] [Nonempty β] (f : α → β) (sp : spt α) :
    fmsp.sp2fm (sptree.map f sp) = o_f f (fmsp.sp2fm sp) := by
  apply Aux.fmap_ext
  intro k
  simp [o_f, Aux.M3PartA.sp2fm_look, Aux.lookup_map]

/- HOL4: ((substR |==> (==>)) |==> (==>)) (RES_FORALL wfs) (RES_FORALL cwfs) -/
theorem substR_RFORALL :
    FUN_REL (FUN_REL substR (fun p q : Prop => p → q)) (fun p q : Prop => p → q) (RES_FORALL subst.wfs)
      (RES_FORALL cwfs) := by
  intro P Q hr hp s hw
  have h := hw.1
  change subst.wfs (fmsp.sp2fm (sptree.map encode_infer_t s)) at h
  rw [sp2fm_map] at h
  exact hr _ _ ⟨h, hw.2, rfl⟩ (hp _ h)

/- HOL4: (substR |==> (=)) wfs cwfs -/
theorem wfs_rule :
    FUN_REL substR Iff subst.wfs cwfs := by
  rintro fm sp ⟨hw, hs, rfl⟩
  simp [hw, cwfs, rmfmap.swfs, sp2fm_map, hs]

/- HOL4: wf fm /\ swfs (map f fm) ∧ (∀n. ∃y. Var n = f y) ⇒
  ∀x. ∃y. svwalk (map f fm) x = f y -/
theorem svwalk_result_encodable {α β : Type} (fm : spt α) (f : α → term.term β) :
    sptree.wf fm ∧ rmfmap.swfs (sptree.map f fm) ∧ (∀ n, ∃ y, term.Var n = f y) →
      (∀ x, ∃ y, rmfmap.svwalk (sptree.map f fm) x = f y) := by
  rintro ⟨_, hs, hv⟩
  let m := fmsp.sp2fm (sptree.map f fm)
  apply Aux.M3PartA.wf_ind (R := subst.vR m) hs
  intro x ih
  change ∃ y, walk.vwalk m x = f y
  rw [Aux.M3PartA.vwalk_eq hs]
  have look : FLOOKUP m x = (sptree.lookup x fm).map f := by simp [m, FLOOKUP, Aux.M3PartA.sp2fm_look, Aux.lookup_map]
  rw [look]
  cases h : sptree.lookup x fm with
  | none => exact hv x
  | some a =>
    simp only [Option.map_some]
    cases he : f a with
    | Var y =>
      apply ih y
      simp [subst.vR, look, h, he, term.vars]
    | Pair => exact ⟨a, he.symm⟩
    | Const => exact ⟨a, he.symm⟩

/- HOL4: (substR |==> (=) |==> RKC) vwalk cvwalk -/
theorem cvwalk_rule :
    FUN_REL substR (FUN_REL Eq RKC) walk.vwalk cvwalk := by
  rintro fm sp ⟨hw, hs, rfl⟩ k _ rfl
  have hsw : rmfmap.swfs (sptree.map encode_infer_t sp) := by simpa [rmfmap.swfs, sp2fm_map] using hw
  obtain ⟨y, hy⟩ := svwalk_result_encodable sp encode_infer_t ⟨hs, hsw, fun n => ⟨.Infer_Tuvar n,rfl⟩⟩ k
  unfold RKC cvwalk
  rw [hy, decode_left_inverse.1, ← hy]
  simp [rmfmap.svwalk, sp2fm_map]

/- HOL4: term_CASE (encode_infer_t v) vf pf cf =
  infer_t_CASE v
               (cf o DB_tag)
               (λl n. pf (Const Tapp_tag)
                         (Pair (Const (TC_tag n)) (encode_infer_ts l)))
               vf -/
theorem term_CASE_encode {α : Type} (v : infer_t.infer_t) (vf : Nat → α)
    (pf : term.term atom → term.term atom → α) (cf : atom → α) :
    term.term_CASE (encode_infer_t v) vf pf cf =
      infer_t.infer_t_CASE v (cf ∘ DB_tag)
        (fun l n => pf (term.Const Tapp_tag) (term.Pair (term.Const (TC_tag n)) (encode_infer_ts l))) vf := by
  cases v <;> rfl

/- HOL4: wf (map encode_infer_t s) ⇒ swfs (map encode_infer_t s) ⇒
  (cvwalk s n =
  case lookup n s of
    NONE => Infer_Tuvar n
  | SOME (Infer_Tvar_db v9) => Infer_Tvar_db v9
  | SOME (Infer_Tapp l n) => Infer_Tapp l n
  | SOME (Infer_Tuvar u) => cvwalk s u) -/
theorem cvwalk_thm (s : spt infer_t.infer_t) (n : Nat) :
    sptree.wf (sptree.map encode_infer_t s) → rmfmap.swfs (sptree.map encode_infer_t s) →
      cvwalk s n =
        (match sptree.lookup n s with
        | none => infer_t.Infer_Tuvar n
        | some (infer_t.Infer_Tvar_db v9) => infer_t.Infer_Tvar_db v9
        | some (infer_t.Infer_Tapp l n) => infer_t.Infer_Tapp l n
        | some (infer_t.Infer_Tuvar u) => cvwalk s u) := by
  intro _ hw
  unfold cvwalk rmfmap.svwalk
  rw [Aux.M3PartA.vwalk_eq hw]
  cases h : sptree.lookup n s with
  | none => simp [FLOOKUP, Aux.M3PartA.sp2fm_look, Aux.lookup_map, h, decode_infer_t]
  | some a =>
    cases a <;> simp [FLOOKUP, Aux.M3PartA.sp2fm_look, Aux.lookup_map, h, encode_infer_t, decode_infer_t, decode_left_inverse.2]

/- HOL4: !s it. cwfs s ==>
         ?it'. swalk (map encode_infer_t s) (encode_infer_t it) =
               encode_infer_t it' -/
theorem swalk_result_encodable :
    ∀ s it,
      cwfs s → (∃ it', rmfmap.swalk (sptree.map encode_infer_t s) (encode_infer_t it) = encode_infer_t it') := by
  intro s it h
  cases it with
  | Infer_Tvar_db n => exact ⟨.Infer_Tvar_db n, rfl⟩
  | Infer_Tapp ts tc => exact ⟨.Infer_Tapp ts tc, rfl⟩
  | Infer_Tuvar n =>
    exact svwalk_result_encodable s encode_infer_t ⟨h.2, h.1, fun k => ⟨.Infer_Tuvar k,rfl⟩⟩ n

/- HOL4: cwfs s ==>
  swalk (map encode_infer_t s) (encode_infer_t it) =
  encode_infer_t (cwalk s it) -/
theorem swalk_elim (s : spt infer_t.infer_t) (it : infer_t.infer_t) :
    cwfs s → rmfmap.swalk (sptree.map encode_infer_t s) (encode_infer_t it) = encode_infer_t (cwalk s it) := by
  intro h
  obtain ⟨u, hu⟩ := swalk_result_encodable s it h
  simp [cwalk, hu, decode_left_inverse.1]

/- HOL4: (substR |==> RKC |==> RKC) walk cwalk -/
theorem substR_walk :
    FUN_REL substR (FUN_REL RKC RKC) walk.walk cwalk := by
  rintro fm sp ⟨hw, hs, rfl⟩ a t (rfl : encode_infer_t t = a)
  have hc : cwfs sp := ⟨by simpa [rmfmap.swfs, sp2fm_map] using hw, hs⟩
  simpa [rmfmap.swalk, sp2fm_map, RKC] using (swalk_elim sp t hc).symm

/- HOL4: cwfs s ⇒
  (cwalk s it =
  case it of Infer_Tvar_db v8 => Infer_Tvar_db v8 | Infer_Tapp l n => Infer_Tapp l n | Infer_Tuvar v => cvwalk s v) -/
theorem cwalk_thm (s : spt infer_t.infer_t) (it : infer_t.infer_t) :
    cwfs s →
      cwalk s it =
        (match it with
        | infer_t.Infer_Tvar_db v8 => infer_t.Infer_Tvar_db v8
        | infer_t.Infer_Tapp l n => infer_t.Infer_Tapp l n
        | infer_t.Infer_Tuvar v => cvwalk s v) := by
  intro h
  cases it <;> simp [cwalk, cvwalk, encode_infer_t, rmfmap.swalk, rmfmap.svwalk, walk.walk, decode_infer_t, decode_left_inverse.2]

/- HOL4: cwfs s ==>
  (soc (map encode_infer_t s) (encode_infer_ts its) n ⇔
     EXISTS (λi. soc (map encode_infer_t s) (encode_infer_t i) n) its) -/
theorem soc_encode_ts (s : spt infer_t.infer_t) (its : List infer_t.infer_t) (n : Nat) :
    cwfs s →
      (rmfmap.soc (sptree.map encode_infer_t s) (encode_infer_ts its) n ↔
        EXISTS (fun i => rmfmap.soc (sptree.map encode_infer_t s) (encode_infer_t i) n) its) := by
  intro _
  induction its <;> simp_all [encode_infer_ts, EXISTS, rmfmap.soc, Aux.M3PartA.oc_pair, Aux.M3PartA.oc_const]

/- HOL4: (substR |==> RKC |==> (=) |==> (=)) oc coc -/
theorem substR_oc :
    FUN_REL substR (FUN_REL RKC (FUN_REL Eq Iff)) walkstar.oc coc := by
  rintro fm sp ⟨hw, hs, rfl⟩ a t (rfl : encode_infer_t t = a) k _ rfl
  simp [coc, rmfmap.soc, sp2fm_map]

/- HOL4: cwfs s ⇒
  (coc s it n ⇔
  case cwalk s it of Infer_Tvar_db x => F | Infer_Tapp l n' => EXISTS (λi. coc s i n) l | Infer_Tuvar u => n = u) -/
theorem coc_thm (s : spt infer_t.infer_t) (it : infer_t.infer_t) (n : Nat) :
    cwfs s →
      (coc s it n ↔
        (match cwalk s it with
        | infer_t.Infer_Tvar_db x => False
        | infer_t.Infer_Tapp l n' => EXISTS (fun i => coc s i n) l
        | infer_t.Infer_Tuvar u => n = u)) := by
  intro hw
  let m := fmsp.sp2fm (sptree.map encode_infer_t s)
  have hf : subst.wfs m := hw.1
  change walkstar.oc m _ _ ↔ _
  rw [Aux.M3PartA.oc_walk hf, show walk.walk m (encode_infer_t it) = _ from swalk_elim s it hw]
  cases he : cwalk s it with
  | Infer_Tvar_db => simp [encode_infer_t, Aux.M3PartA.oc_const]
  | Infer_Tapp l tc =>
    simpa [encode_infer_t, Aux.M3PartA.oc_pair, Aux.M3PartA.oc_const, m, coc, rmfmap.soc] using soc_encode_ts s l n hw
  | Infer_Tuvar u =>
    have he' := swalk_elim s it hw
    rw [he, encode_infer_t] at he'
    have hu : ¬FDOM m u := by
      cases it with
      | Infer_Tvar_db => cases he'
      | Infer_Tapp => cases he'
      | Infer_Tuvar v => exact Aux.M3PartA.vwalk_var_free hf v u he'
    exact Aux.M3PartA.oc_free_var hf hu

/- HOL4: fm2sp (fm \\ k) = delete k $ fm2sp fm -/
theorem fm2sp_delete {α : Type} (fm : fmap Nat α) (k : Nat) :
    fmsp.fm2sp (fdomsub fm k) = sptree.delete k (fmsp.fm2sp fm) := by
  apply Aux.M3PartA.tree_eq_of_lookup (Aux.M3PartA.fm2sp_spec _).1 (Aux.M3PartA.wf_delete _ _ (Aux.M3PartA.fm2sp_spec _).1)
  intro v
  rw [(Aux.M3PartA.fm2sp_spec _).2, Aux.lookup_delete, (Aux.M3PartA.fm2sp_spec _).2]
  by_cases h : v = k <;> simp [fdomsub,DRESTRICT,COMPL,INSERT,EMPTY,h]

/- HOL4: ∀fm. domain (fm2sp fm) = FDOM fm -/
theorem domain_fm2sp {α : Type} :
    ∀ (fm : fmap Nat α), sptree.domain (fmsp.fm2sp fm) = FDOM fm := by
  intro m
  funext k
  apply propext
  rw [Aux.domain_iff, Aux.FDOM_iff]
  simp [(Aux.M3PartA.fm2sp_spec m).2]

/- HOL4: swfs s ∧ wf s ⇒ swalk s (encode_infer_ts ts) ≠ Var v -/
theorem swalk_encode_infer_ts_EQ_VAR (s : spt (term.term atom)) (ts : List infer_t.infer_t) (v : Nat) :
    rmfmap.swfs s ∧ sptree.wf s → rmfmap.swalk s (encode_infer_ts ts) ≠ term.Var v := by
  intro h
  cases ts <;> simp [rmfmap.swalk, encode_infer_ts, walk.walk]

/- HOL4: encode_infer_t x ≠ encode_infer_ts l -/
theorem encode_t_vs_ts (x : infer_t.infer_t) (l : List infer_t.infer_t) :
    encode_infer_t x ≠ encode_infer_ts l := by
  cases x <;> cases l <;> simp [encode_infer_t, encode_infer_ts]
  rename_i t ts
  cases t <;> simp [encode_infer_t]

/- HOL4: wf s ⇒ swalk s (encode_infer_ts ts) = encode_infer_ts ts -/
theorem swalk_encode_infer_ts (s : spt (term.term atom)) (ts : List infer_t.infer_t) :
    sptree.wf s → rmfmap.swalk s (encode_infer_ts ts) = encode_infer_ts ts := by
  intro h
  cases ts <;> rfl

/- HOL4: ∀s t1 t2 s'. swfs s ∧ wf s ∧ sunify s t1 t2 = SOME s' ⇒ wf s' -/
theorem sunify_wf {α : Type} :
    ∀ (s : spt (term.term α)) t1 t2 s',
      rmfmap.swfs s ∧ sptree.wf s ∧ rmfmap.sunify s t1 t2 = some s' → sptree.wf s' := by
  rintro s a b sx ⟨_, _, h⟩
  unfold rmfmap.sunify at h
  cases he : unifDef.unify (fmsp.sp2fm s) a b <;> simp_all
  subst sx
  exact (Aux.M3PartA.fm2sp_spec _).1

/- HOL4: wf s ∧ swfs s ⇒
  sunify s (Const c1) (Const c2) = if c1 = c2 then SOME s else NONE -/
theorem sunify_constconst {α : Type} (s : spt (term.term α)) (c1 c2 : α) :
    sptree.wf s ∧ rmfmap.swfs s →
      rmfmap.sunify s (term.Const c1) (term.Const c2) = (if c1 = c2 then some s else none) := by
  rintro ⟨hs,hw⟩
  change subst.wfs _ at hw
  simp only [rmfmap.sunify, unifDef.unify, WFREC, hw, if_true, walk.walk]
  by_cases he : c1 = c2 <;> simp [he, Aux.M3PartA.fm2sp_sp2fm hs]

/- HOL4: wf s ∧ swfs s ⇒
  sunify s (Pair (Const c1) t1) (Pair (Const c2) t2) =
  if c1 = c2 then sunify s t1 t2 else NONE -/
theorem sunify_pairconstconst {α : Type} (s : spt (term.term α)) (c1 : α) (t1 : term.term α) (c2 : α)
    (t2 : term.term α) :
    sptree.wf s ∧ rmfmap.swfs s →
      rmfmap.sunify s (term.Pair (term.Const c1) t1) (term.Pair (term.Const c2) t2) =
        (if c1 = c2 then rmfmap.sunify s t1 t2 else none) := by
  rintro ⟨_,hw⟩
  simp only [rmfmap.sunify,Aux.M3PartA.tagged_pair hw]
  split <;> rfl

/- HOL4: ∀st1t2 s pt1 pt2 s'.
    st1t2 = (s,pt1,pt2) ∧ swfs (map encode_infer_t s) ∧ wf s ∧
    ((∃t1 t2. pt1 = encode_infer_t t1 ∧ pt2 = encode_infer_t t2) ∨
     (∃ts1 ts2. pt1 = encode_infer_ts ts1 ∧ pt2 = encode_infer_ts ts2)) ∧
    sunify (map encode_infer_t s) pt1 pt2 = SOME s' ⇒
    ∃m. s' = map encode_infer_t m -/
theorem sunify_result_encodable :
    ∀ st1t2 s pt1 pt2 s',
      st1t2 = (s, pt1, pt2) ∧
          rmfmap.swfs (sptree.map encode_infer_t s) ∧
            sptree.wf s ∧
              ((∃ t1 t2, pt1 = encode_infer_t t1 ∧ pt2 = encode_infer_t t2) ∨
                  (∃ ts1 ts2, pt1 = encode_infer_ts ts1 ∧ pt2 = encode_infer_ts ts2)) ∧
                rmfmap.sunify (sptree.map encode_infer_t s) pt1 pt2 = some s' →
        (∃ m, s' = sptree.map encode_infer_t m) := by
  rintro _ s a b sx ⟨rfl,hw,hs,hab,he⟩
  let enc := fun (t : spt infer_t.infer_t) => fmsp.sp2fm (sptree.map encode_infer_t t)
  let ok := fun a b => (∃ x y, a = encode_infer_t x ∧ b = encode_infer_t y) ∨
    (∃ xs ys, a = encode_infer_ts xs ∧ b = encode_infer_ts ys)
  let P := fun (p : subst.subst atom × term.term atom × term.term atom) =>
    ∀ sp, cwfs sp → p.1 = enc sp → ok p.2.1 p.2.2 → ∀ n, unifDef.unify p.1 p.2.1 p.2.2 = some n →
      ∃ z, sptree.wf z ∧ n = enc z
  have H (p) : P p := by
    apply Aux.M3PartA.wf_ind (Aux.M3PartA.hol_wf (Aux.M3PartA.wf_tc
      (Aux.M3PartA.wellFounded_of_WF Aux.M3PartA.unify_order_wf))) P _ p
    rintro ⟨m,t,u⟩ ih sp hc (rfl : m = enc sp) htu n hn
    let m := enc sp
    have hf : subst.wfs m := hc.1
    change unifDef.unify m t u = some n at hn
    have same := Aux.M3PartA.result_self hf t u
    have stay (h : some m = some n) : ∃ z, sptree.wf z ∧ n = enc z :=
      ⟨sp,hc.2,(Option.some.inj h).symm⟩
    have insert (v) (x : infer_t.infer_t) (h : some (FUPDATE m (v,encode_infer_t x)) = some n) :
        ∃ z, sptree.wf z ∧ n = enc z := by
      refine ⟨sptree.insert v x sp,Aux.M3PartA.wf_insert _ _ _ hc.2,?_⟩
      rw [← Option.some.inj h]
      simp [m,enc,sp2fm_map,Aux.M3PartA.sp2fm_insert,Aux.M3PartA.of_update]
    rcases htu with ⟨x,y,rfl,rfl⟩ | ⟨xs,ys,rfl,rfl⟩
    · have ht : walk.walk m (encode_infer_t x) = _ := swalk_elim sp x hc
      have hu : walk.walk m (encode_infer_t y) = _ := swalk_elim sp y hc
      rw [Aux.M3PartA.unify_eq hf,ht,hu] at hn
      cases hx : cwalk sp x <;> cases hy : cwalk sp y <;> rw [hx] at ht <;> rw [hy] at hu <;>
        simp only [hx,hy,encode_infer_t] at hn
      case Infer_Tapp.Infer_Tapp l c r d =>
        have h1 := (Aux.M3PartA.pair_order hf hf same.2.1 ht hu (fun _ h => Or.inr h)).2
        have h2 := (Aux.M3PartA.pair_order hf hf same.2.1
          (t := term.Pair (term.Const (TC_tag c)) (encode_infer_ts l))
          (u := term.Pair (term.Const (TC_tag d)) (encode_infer_ts r)) rfl rfl (fun _ h => Or.inr h)).2
        simp only [Aux.M3PartA.unify_same hf,Option.bind_some,Aux.M3PartA.tagged_pair hf] at hn
        split at hn
        · exact ih _ (.step _ _ _ (.base _ _ h2) (.base _ _ h1)) sp hc rfl (Or.inr ⟨l,r,rfl,rfl⟩) n hn
        · contradiction
      case Infer_Tuvar.Infer_Tuvar v w =>
        split at hn
        · exact stay hn
        · exact insert v (.Infer_Tuvar w) hn
      case Infer_Tvar_db.Infer_Tvar_db => split at hn <;> first | exact stay hn | contradiction
      all_goals first | contradiction | (
        unfold unifDef.ext_s_check at hn
        split at hn <;> first | contradiction | exact insert _ (.Infer_Tvar_db _) hn | exact insert _ (.Infer_Tapp _ _) hn)
    · cases xs <;> cases ys <;> simp only [encode_infer_ts] at hn
      case cons.cons x xs y ys =>
        have h1 := (Aux.M3PartA.pair_order hf hf same.2.1 (t := term.Pair (encode_infer_t x) (encode_infer_ts xs))
          (u := term.Pair (encode_infer_t y) (encode_infer_ts ys)) rfl rfl (fun _ h => Or.inr h)).1
        rw [Aux.M3PartA.unify_pairs hf rfl rfl] at hn
        cases h : unifDef.unify m (encode_infer_t x) (encode_infer_t y) with
        | none => simp [h] at hn
        | some z =>
          obtain ⟨sp',hw',ez⟩ := ih _ (.base _ _ h1) sp hc rfl (Or.inl ⟨x,y,rfl,rfl⟩) z h
          obtain ⟨hz,hs',hv⟩ := Aux.M3PartA.unify_properties _ _ _ _ hf h
          have h2 := (Aux.M3PartA.pair_order hf hz hs' (t := term.Pair (encode_infer_t x) (encode_infer_ts xs))
            (u := term.Pair (encode_infer_t y) (encode_infer_ts ys)) rfl rfl (fun k hk => h1.2.2.1 k (hv k hk))).2
          exact ih _ (.base _ _ h2) sp' ⟨by change subst.wfs (enc sp'); rwa [← ez],hw'⟩ ez (Or.inr ⟨xs,ys,rfl,rfl⟩) n (by simpa [h] using hn)
      case nil.nil => exact stay ((Aux.M3PartA.unify_same hf _).symm.trans hn)
      all_goals simp [Aux.M3PartA.unify_eq hf,walk.walk] at hn
  change (unifDef.unify (enc s) a b).map fmsp.fm2sp = some sx at he
  cases h : unifDef.unify (enc s) a b with
  | none => simp [h] at he
  | some n =>
    obtain ⟨z,hz,rfl⟩ := H (enc s,a,b) s ⟨hw,hs⟩ rfl hab n h
    exact ⟨z, (Option.some.inj (by simpa only [h,Option.map_some] using he)).symm.trans
      (Aux.M3PartA.fm2sp_sp2fm ((Aux.M3PartA.wf_map _ _).2 hz))⟩

/- HOL4: cwfs s ==> map decode_infer_t (map encode_infer_t s) = s -/
theorem map_decode_encode (s : spt infer_t.infer_t) :
    cwfs s → sptree.map decode_infer_t (sptree.map encode_infer_t s) = s := by
  intro h
  clear h
  induction s <;> simp_all [sptree.map, decode_left_inverse.1]

/- HOL4: cwfs s ⇒
  sunify (map encode_infer_t s) (encode_infer_t t1) (encode_infer_t t2) =
  OPTION_MAP (map encode_infer_t) (cunify s t1 t2) -/
theorem sunify_t_elim (s : spt infer_t.infer_t) (t1 t2 : infer_t.infer_t) :
    cwfs s →
      rmfmap.sunify (sptree.map encode_infer_t s) (encode_infer_t t1) (encode_infer_t t2) =
        OPTION_MAP (sptree.map encode_infer_t) (cunify s t1 t2) := by
  intro hw
  unfold cunify
  cases h : rmfmap.sunify (sptree.map encode_infer_t s) (encode_infer_t t1) (encode_infer_t t2) with
  | none => rfl
  | some t =>
    obtain ⟨u,rfl⟩ := sunify_result_encodable _ s _ _ t ⟨rfl, hw.1, hw.2, Or.inl ⟨t1,t2,rfl,rfl⟩, h⟩
    change some _ = some (sptree.map _ (sptree.map _ _))
    have inv (x : spt infer_t.infer_t) : sptree.map decode_infer_t (sptree.map encode_infer_t x) = x := by
      induction x <;> simp_all [sptree.map, decode_left_inverse.1]
    rw [inv]

/- HOL4: OPTION_MAP f (infer_t_CASE arg x y z) =
  infer_t_CASE arg (OPTION_MAP f o x) (λl n. OPTION_MAP f (y l n))
               (OPTION_MAP f o z) -/
theorem option_map_itcase {α β : Type} (f : α → β) (arg : infer_t.infer_t) (x : Nat → Option α)
    (y : List infer_t.infer_t → Nat → Option α) (z : Nat → Option α) :
    OPTION_MAP f (infer_t.infer_t_CASE arg x y z) =
      infer_t.infer_t_CASE arg (OPTION_MAP f ∘ x) (fun l n => OPTION_MAP f (y l n)) (OPTION_MAP f ∘ z) := by
  cases arg <;> rfl

/- HOL4: OPTION_MAP f (COND g t e) = COND g (OPTION_MAP f t) (OPTION_MAP f e) -/
theorem option_map_COND {α β : Type} (f : α → β) (g : Prop) (t e : Option α) :
    OPTION_MAP f (if g then t else e) = (if g then OPTION_MAP f t else OPTION_MAP f e) := by
  by_cases h : g <;> simp [h]

/- HOL4: sptree$map f (COND g t e) = COND g (map f t) (map f e) -/
theorem sptree_map_COND {α β : Type} (f : α → β) (g : Prop) (t e : spt α) :
    sptree.map f (if g then t else e) = (if g then sptree.map f t else sptree.map f e) := by
  by_cases h : g <;> simp [h]

/- HOL4: SOME (COND g t e) = COND g (SOME t) (SOME e) -/
theorem SOME_COND {α : Type} (g : Prop) (t e : α) :
    some (if g then t else e) = (if g then some t else some e) := by
  by_cases h : g <;> simp [h]

/- HOL4: OPTION_MAP f (OPTION_BIND m mf) =
  OPTION_BIND m (OPTION_MAP f o mf) -/
theorem OPTION_MAP_BIND {α β γ : Type} (f : β → γ) (m : Option α) (mf : α → Option β) :
    OPTION_MAP f (HOL.OPTION_BIND m mf) = HOL.OPTION_BIND m (OPTION_MAP f ∘ mf) := by
  cases m <;> rfl

/- HOL4: OPTION_BIND (OPTION_MAP f m) mf =
  OPTION_BIND m (mf o f) -/
theorem OPTION_BIND_MAP {α β γ : Type} (f : α → β) (m : Option α) (mf : β → Option γ) :
    HOL.OPTION_BIND (OPTION_MAP f m) mf = HOL.OPTION_BIND m (mf ∘ f) := by
  cases m <;> rfl

/- HOL4: swfs s ∧ sunify s t1 t2 = SOME s' ⇒ swfs s' -/
theorem sunify_preserves_swfs {α : Type} (s : spt (term.term α)) (t1 t2 : term.term α)
    (s' : spt (term.term α)) :
    rmfmap.swfs s ∧ rmfmap.sunify s t1 t2 = some s' → rmfmap.swfs s' := by
  rintro ⟨hw,he⟩
  cases h : unifDef.unify (fmsp.sp2fm s) t1 t2 with
  | none => simp [rmfmap.sunify,h] at he
  | some m =>
    simp [rmfmap.sunify,h] at he
    subst s'
    simpa [rmfmap.swfs,Aux.M3PartA.sp2fm_fm2sp] using (Aux.M3PartA.unify_properties _ _ _ _ hw h).1

/- HOL4: (substR |==> RKC |==> RKC |==> OPTREL substR) unify cunify -/
theorem substR_unify :
    FUN_REL substR (FUN_REL RKC (FUN_REL RKC (OPTREL substR))) unifDef.unify cunify := by
  rintro m sp rel _ t (rfl : encode_infer_t t = _) _ u (rfl : encode_infer_t u = _)
  obtain ⟨hs, hw, rfl⟩ := rel
  let S := sptree.map encode_infer_t sp
  have hc : cwfs sp := ⟨by simpa [rmfmap.swfs, sp2fm_map] using hs, hw⟩
  have he := sunify_t_elim sp t u hc
  rw [rmfmap.sunify, sp2fm_map] at he
  cases h : unifDef.unify (o_f encode_infer_t (fmsp.sp2fm sp)) (encode_infer_t t) (encode_infer_t u) with
  | none =>
    rw [h] at he
    cases h' : cunify sp t u <;> simp_all [OPTION_MAP,OPTREL]
  | some m =>
    rw [h] at he
    cases h' : cunify sp t u with
    | none => simp [h',OPTION_MAP] at he
    | some sp' =>
      have ht := sunify_t_elim sp t u hc
      rw [h'] at ht
      have hsp : cwfs sp' := ⟨sunify_preserves_swfs _ _ _ _ ⟨hc.1,ht⟩,
        (Aux.M3PartA.wf_map _ _).1 (sunify_wf _ _ _ _ ⟨hc.1,(Aux.M3PartA.wf_map _ _).2 hw,ht⟩)⟩
      simp only [h',OPTION_MAP,Option.map_some,Option.some.injEq] at he
      have hm := congrArg fmsp.sp2fm he
      rw [Aux.M3PartA.sp2fm_fm2sp,sp2fm_map] at hm
      exact ⟨by rw [hm]; simpa [rmfmap.swfs,sp2fm_map] using hsp.1,hsp.2,hm⟩

/- HOL4: (∀s n. capply_subst s (Infer_Tuvar n) = case lookup n s of NONE => Infer_Tuvar n | SOME it => it) ∧
  (∀ts tc s. capply_subst s (Infer_Tapp ts tc) = Infer_Tapp (MAP (capply_subst s) ts) tc) ∧
  ∀s n. capply_subst s (Infer_Tvar_db n) = Infer_Tvar_db n -/
theorem capply_subst_thm :
    (∀ s n,
        capply_subst s (infer_t.Infer_Tuvar n) =
          (match sptree.lookup n s with
          | none => infer_t.Infer_Tuvar n
          | some it => it)) ∧
      (∀ ts tc s, capply_subst s (infer_t.Infer_Tapp ts tc) = infer_t.Infer_Tapp (MAP (capply_subst s) ts) tc) ∧
        (∀ s n, capply_subst s (infer_t.Infer_Tvar_db n) = infer_t.Infer_Tvar_db n) := by
  refine ⟨?_, ?_, ?_⟩ <;> intros <;> rw [capply_subst]
  split <;> simp_all

/- HOL4: cwfs s ⇒
  (cunify s t1 t2 =
  case cwalk s t1 of
    Infer_Tvar_db x =>
      (case cwalk s t2 of
         Infer_Tvar_db x' => if x = x' then SOME s else NONE
       | Infer_Tapp l n => NONE
       | Infer_Tuvar v42 => SOME (insert v42 (Infer_Tvar_db x) s))
  | Infer_Tapp l n =>
    (case cwalk s t2 of
       Infer_Tvar_db x => NONE
     | Infer_Tapp l' n' => if n = n' then cunifyl s l l' else NONE
     | Infer_Tuvar v34 => if EXISTS (λi. coc s i v34) l then NONE else SOME (insert v34 (Infer_Tapp l n) s))
  | Infer_Tuvar v1 =>
    case cwalk s t2 of
      Infer_Tvar_db x => SOME (insert v1 (Infer_Tvar_db x) s)
    | Infer_Tapp l n => if EXISTS (λi. coc s i v1) l then NONE else SOME (insert v1 (Infer_Tapp l n) s)
    | Infer_Tuvar v2 => if v1 = v2 then SOME s else SOME (insert v1 (Infer_Tuvar v2) s)) -/
theorem cunify_thm (s : spt infer_t.infer_t) (t1 t2 : infer_t.infer_t) :
    cwfs s →
      cunify s t1 t2 =
        (match cwalk s t1 with
        | infer_t.Infer_Tvar_db x =>
          (match cwalk s t2 with
          | infer_t.Infer_Tvar_db x' => (if x = x' then some s else none)
          | infer_t.Infer_Tapp l n => none
          | infer_t.Infer_Tuvar v42 => some (sptree.insert v42 (infer_t.Infer_Tvar_db x) s))
        | infer_t.Infer_Tapp l n =>
          (match cwalk s t2 with
          | infer_t.Infer_Tvar_db x => none
          | infer_t.Infer_Tapp l' n' => (if n = n' then cunifyl s l l' else none)
          | infer_t.Infer_Tuvar v34 =>
            (if EXISTS (fun i => coc s i v34) l then none
            else some (sptree.insert v34 (infer_t.Infer_Tapp l n) s)))
        | infer_t.Infer_Tuvar v1 =>
          (match cwalk s t2 with
          | infer_t.Infer_Tvar_db x => some (sptree.insert v1 (infer_t.Infer_Tvar_db x) s)
          | infer_t.Infer_Tapp l n =>
            (if EXISTS (fun i => coc s i v1) l then none
            else some (sptree.insert v1 (infer_t.Infer_Tapp l n) s))
          | infer_t.Infer_Tuvar v2 =>
            (if v1 = v2 then some s else some (sptree.insert v1 (infer_t.Infer_Tuvar v2) s)))) := by
  intro hw
  let m := fmsp.sp2fm (sptree.map encode_infer_t s)
  have hf : subst.wfs m := hw.1
  let D := fun (n : subst.subst atom) => sptree.map decode_infer_t (fmsp.fm2sp n)
  have undo (sp : spt infer_t.infer_t) : sptree.map decode_infer_t (sptree.map encode_infer_t sp) = sp := by
    induction sp <;> simp_all [sptree.map,decode_left_inverse.1]
  have dm : D m = s := by
    simp [D,m,Aux.M3PartA.fm2sp_sp2fm ((Aux.M3PartA.wf_map _ _).2 hw.2),undo]
  have ins (v : Nat) (x : infer_t.infer_t) :
      D (FUPDATE m (v,encode_infer_t x)) = sptree.insert v x s := by
    have e : FUPDATE m (v,encode_infer_t x) = fmsp.sp2fm (sptree.map encode_infer_t (sptree.insert v x s)) := by
      simp [m,sp2fm_map,Aux.M3PartA.sp2fm_insert,Aux.M3PartA.of_update]
    rw [e]
    unfold D
    rw [Aux.M3PartA.fm2sp_sp2fm ((Aux.M3PartA.wf_map _ _).2 (Aux.M3PartA.wf_insert _ _ _ hw.2)),undo]
  have occ (l : List infer_t.infer_t) (k : typeSystem.type_ident) (v : Nat) :
      walkstar.oc m (encode_infer_t (.Infer_Tapp l k)) v ↔ EXISTS (fun i => coc s i v) l := by
    simpa [encode_infer_t,Aux.M3PartA.oc_pair,Aux.M3PartA.oc_const,m,coc,rmfmap.soc] using soc_encode_ts s l v hw
  simp only [cunify,rmfmap.sunify,Option.map_map]
  change (unifDef.unify m _ _).map D = _
  rw [Aux.M3PartA.unify_eq hf,show walk.walk m (encode_infer_t t1) = _ from swalk_elim s t1 hw,
    show walk.walk m (encode_infer_t t2) = _ from swalk_elim s t2 hw]
  cases cwalk s t1 <;> cases cwalk s t2
  all_goals simp only [encode_infer_t]
  all_goals try simp only [Aux.M3PartA.tagged_pair hf,Aux.M3PartA.unify_same hf,Option.bind_some,
    if_true,atom.TC_tag.injEq,atom.DB_tag.injEq,unifDef.ext_s_check,Aux.M3PartA.oc_const,if_false]
  all_goals try rfl
  all_goals
    have iv := fun v n => ins v (.Infer_Tuvar n)
    have idb := fun v n => ins v (.Infer_Tvar_db n)
    have ia := fun v l n => ins v (.Infer_Tapp l n)
    simp only [encode_infer_t] at iv idb ia occ
    try simp only [occ,Option.map_some,iv,idb,ia,dm]
    repeat' split <;> simp_all only [if_true,if_false,Option.map_some,Option.map_none,iv,idb,ia,dm]
    all_goals simp [cunifyl,rmfmap.sunify,m,D,Option.map_map,Function.comp_def] <;> split <;> rfl

/- HOL4: cwfs s ⇒
  (cunifyl s [] [] = SOME s) -/
theorem cunifyl_NIL2 (s : spt infer_t.infer_t) :
    cwfs s → cunifyl s [] [] = some s := by
  intro hw
  unfold cunifyl
  rw [encode_infer_ts, sunify_constconst _ _ _ ⟨(Aux.M3PartA.wf_map _ _).2 hw.2,hw.1⟩]
  simp [map_decode_encode _ hw]

/- HOL4: cwfs s ⇒
  (cunifyl s [] (t2::ts2) = NONE) -/
theorem cunifyl_NILCONS (s : spt infer_t.infer_t) (t2 : infer_t.infer_t) (ts2 : List infer_t.infer_t) :
    cwfs s → cunifyl s [] (t2 :: ts2) = none := by
  intro hw
  have h : subst.wfs (fmsp.sp2fm (sptree.map encode_infer_t s)) := hw.1
  simp [cunifyl, rmfmap.sunify, unifDef.unify, WFREC, h, encode_infer_ts, walk.walk]

/- HOL4: cwfs s ⇒
  (cunifyl s (t1::ts1) [] = NONE) -/
theorem cunifyl_CONSNIL (s : spt infer_t.infer_t) (t1 : infer_t.infer_t) (ts1 : List infer_t.infer_t) :
    cwfs s → cunifyl s (t1 :: ts1) [] = none := by
  intro hw
  have h : subst.wfs (fmsp.sp2fm (sptree.map encode_infer_t s)) := hw.1
  simp [cunifyl, rmfmap.sunify, unifDef.unify, WFREC, h, encode_infer_ts, walk.walk]

/- HOL4: cwfs s ⇒
  (cunifyl s (t1::ts1) (t2::ts2) = do x <- cunify s t1 t2; cunifyl x ts1 ts2 od) -/
theorem cunifyl_CONS2 (s : spt infer_t.infer_t) (t1 : infer_t.infer_t) (ts1 : List infer_t.infer_t)
    (t2 : infer_t.infer_t) (ts2 : List infer_t.infer_t) :
    cwfs s → cunifyl s (t1 :: ts1) (t2 :: ts2) = OPTION_BIND (cunify s t1 t2) (fun x => cunifyl x ts1 ts2) := by
  intro hw
  let m := fmsp.sp2fm (sptree.map encode_infer_t s)
  have hf : subst.wfs m := hw.1
  have eqn := sunify_t_elim s t1 t2 hw
  unfold rmfmap.sunify at eqn
  change (unifDef.unify m _ _).map _ = _ at eqn
  unfold cunifyl rmfmap.sunify
  rw [encode_infer_ts,encode_infer_ts]
  rw [Aux.M3PartA.unify_pairs hf rfl rfl]
  cases h : unifDef.unify m (encode_infer_t t1) (encode_infer_t t2) with
  | none =>
    cases e : cunify s t1 t2 <;> simp_all [OPTION_MAP,OPTION_BIND]
  | some n =>
    cases e : cunify s t1 t2 with
    | none => simp [h,e,OPTION_MAP] at eqn
    | some t =>
      simp only [h,e,OPTION_MAP,Option.map_some,Option.some.injEq] at eqn
      simp only [Option.bind_some,OPTION_BIND,e]
      rw [← eqn,Aux.M3PartA.sp2fm_fm2sp]

/- HOL4: cwfs s0 ∧ cunify s0 t1 t2 = SOME s ⇒ cwfs s -/
theorem cunify_preserves_cwfs (s0 : spt infer_t.infer_t) (t1 t2 : infer_t.infer_t)
    (s : spt infer_t.infer_t) :
    cwfs s0 ∧ cunify s0 t1 t2 = some s → cwfs s := by
  rintro ⟨hw, he⟩
  have ht := sunify_t_elim s0 t1 t2 hw
  rw [he] at ht
  have hs := sunify_preserves_swfs _ _ _ _ ⟨hw.1, ht⟩
  have hf := sunify_wf _ _ _ _ ⟨hw.1,(Aux.M3PartA.wf_map _ _).2 hw.2, ht⟩
  exact ⟨hs, (Aux.M3PartA.wf_map _ _).1 hf⟩

/- HOL4: cwfs s ⇒
  cunifyl s ts1 ts2 =
  case (ts1,ts2) of
    ([],[]) => SOME s
  | (t1::ts1, t2::ts2) => do s' <- cunify s t1 t2; cunifyl s' ts1 ts2 od
  | _ => NONE -/
theorem cunifyl_thm (s : spt infer_t.infer_t) (ts1 ts2 : List infer_t.infer_t) :
    cwfs s →
      cunifyl s ts1 ts2 =
        (match (ts1, ts2) with
        | ([], []) => some s
        | ([], v10 :: v11) => none
        | (t1 :: ts1, []) => none
        | (t1 :: ts1, t2 :: ts2) => OPTION_BIND (cunify s t1 t2) (fun s' => cunifyl s' ts1 ts2)) := by
  intro h
  cases ts1 <;> cases ts2 <;> first | apply cunifyl_NIL2 _ h | apply cunifyl_CONSNIL _ _ _ h | apply cunifyl_NILCONS _ _ _ h | apply cunifyl_CONS2 _ _ _ _ _ h

/- HOL4: wfs (encode_infer_t o_f sp2fm s) ⇒
  walkstar (encode_infer_t o_f sp2fm s) t = case t of Var v => (case vwalk (encode_infer_t o_f sp2fm s) v of Pair a b => Pair (walkstar (encode_infer_t o_f sp2fm s) a) (walkstar (encode_infer_t o_f sp2fm s) b) | u => u) | Pair t1 t2 => Pair (walkstar (encode_infer_t o_f sp2fm s) t1) (walkstar (encode_infer_t o_f sp2fm s) t2) | Const c => Const c -/
theorem walkstar1 (s : spt infer_t.infer_t) (t : term.term atom) :
    subst.wfs (o_f encode_infer_t (fmsp.sp2fm s)) →
      walkstar.walkstar (o_f encode_infer_t (fmsp.sp2fm s)) t =
        (match t with
        | term.Var v =>
          (match walk.vwalk (o_f encode_infer_t (fmsp.sp2fm s)) v with
          | term.Pair a b =>
            term.Pair (walkstar.walkstar (o_f encode_infer_t (fmsp.sp2fm s)) a)
              (walkstar.walkstar (o_f encode_infer_t (fmsp.sp2fm s)) b)
          | u => u)
        | term.Pair t1 t2 =>
          term.Pair (walkstar.walkstar (o_f encode_infer_t (fmsp.sp2fm s)) t1)
            (walkstar.walkstar (o_f encode_infer_t (fmsp.sp2fm s)) t2)
        | term.Const c => term.Const c) := by
  intro hw
  rw [Aux.M3PartA.walkstar_eq hw]
  cases t with
  | Var v =>
    simp only [walk.walk]
    cases walk.vwalk _ v <;> rfl
  | Pair => rfl
  | Const => rfl

/- HOL4: wfs (encode_infer_t o_f sp2fm s) ⇒
  (walkstar (encode_infer_t o_f sp2fm s) (Var v) = (case vwalk (encode_infer_t o_f sp2fm s) v of Pair a b => Pair (walkstar (encode_infer_t o_f sp2fm s) a) (walkstar (encode_infer_t o_f sp2fm s) b) | u => u)) ∧ (walkstar (encode_infer_t o_f sp2fm s) (Pair t1 t2) = Pair (walkstar (encode_infer_t o_f sp2fm s) t1) (walkstar (encode_infer_t o_f sp2fm s) t2)) ∧ (walkstar (encode_infer_t o_f sp2fm s) (Const c) = Const c) -/
theorem walkstar2 (s : spt infer_t.infer_t) (v : Nat) (t1 t2 : term.term atom) (c : atom) :
    subst.wfs (o_f encode_infer_t (fmsp.sp2fm s)) →
      walkstar.walkstar (o_f encode_infer_t (fmsp.sp2fm s)) (term.Var v) =
          (match walk.vwalk (o_f encode_infer_t (fmsp.sp2fm s)) v with
          | term.Pair a b =>
            term.Pair (walkstar.walkstar (o_f encode_infer_t (fmsp.sp2fm s)) a)
              (walkstar.walkstar (o_f encode_infer_t (fmsp.sp2fm s)) b)
          | u => u) ∧
        walkstar.walkstar (o_f encode_infer_t (fmsp.sp2fm s)) (term.Pair t1 t2) =
            term.Pair (walkstar.walkstar (o_f encode_infer_t (fmsp.sp2fm s)) t1)
              (walkstar.walkstar (o_f encode_infer_t (fmsp.sp2fm s)) t2) ∧
          walkstar.walkstar (o_f encode_infer_t (fmsp.sp2fm s)) (term.Const c) = term.Const c := by
  intro h
  exact ⟨walkstar1 s _ h, walkstar1 s _ h, walkstar1 s _ h⟩

/- HOL4: wf s ⇒ wfs (encode_infer_t o_f sp2fm s) ⇒
  vwalk (encode_infer_t o_f sp2fm s) v =
  encode_infer_t (cvwalk s v) -/
theorem cvwalk_rwt (s : spt infer_t.infer_t) (v : Nat) :
    sptree.wf s →
      subst.wfs (o_f encode_infer_t (fmsp.sp2fm s)) →
        walk.vwalk (o_f encode_infer_t (fmsp.sp2fm s)) v = encode_infer_t (cvwalk s v) := by
  intro hs hw
  exact (cvwalk_rule _ _ ⟨hw, hs, rfl⟩ v v rfl).symm

/- HOL4: wfs (encode_infer_t o_f sp2fm s) ⇒
  decode_infer_ts (walkstar (encode_infer_t o_f sp2fm s) (encode_infer_ts l)) =
  MAP (cwalkstar s) l -/
theorem decode_infer_ts_walkstar (s : spt infer_t.infer_t) (l : List infer_t.infer_t) :
    subst.wfs (o_f encode_infer_t (fmsp.sp2fm s)) →
      decode_infer_ts (walkstar.walkstar (o_f encode_infer_t (fmsp.sp2fm s)) (encode_infer_ts l)) =
        MAP (cwalkstar s) l := by
  intro hw
  induction l <;> simp_all [encode_infer_ts, Aux.M3PartA.walkstar_pair hw, Aux.M3PartA.walkstar_const hw, decode_infer_ts, cwalkstar, MAP]

/- HOL4: cwfs s ⇒
  cwalkstar s it =
  case it of
    Infer_Tvar_db c => Infer_Tvar_db c
  | Infer_Tapp l n => Infer_Tapp (MAP (cwalkstar s) l) n
  | Infer_Tuvar v =>
    case cvwalk s v of
      Infer_Tvar_db x => Infer_Tvar_db x
    | Infer_Tapp l n => Infer_Tapp (MAP (cwalkstar s) l) n
    | Infer_Tuvar v4 => Infer_Tuvar v4 -/
theorem cwalkstar_thm (s : spt infer_t.infer_t) (it : infer_t.infer_t) :
    cwfs s →
      cwalkstar s it =
        (match it with
        | infer_t.Infer_Tvar_db c => infer_t.Infer_Tvar_db c
        | infer_t.Infer_Tapp l n => infer_t.Infer_Tapp (MAP (cwalkstar s) l) n
        | infer_t.Infer_Tuvar v =>
          (match cvwalk s v with
          | infer_t.Infer_Tvar_db x => infer_t.Infer_Tvar_db x
          | infer_t.Infer_Tapp l n => infer_t.Infer_Tapp (MAP (cwalkstar s) l) n
          | infer_t.Infer_Tuvar v4 => infer_t.Infer_Tuvar v4)) := by
  intro h
  have hw : subst.wfs (o_f encode_infer_t (fmsp.sp2fm s)) := by
    simpa [rmfmap.swfs, sp2fm_map] using h.1
  unfold cwalkstar
  cases it with
  | Infer_Tvar_db n => simp [encode_infer_t, Aux.M3PartA.walkstar_const hw, decode_infer_t]
  | Infer_Tapp l tc =>
    simp [encode_infer_t, Aux.M3PartA.walkstar_const hw, Aux.M3PartA.walkstar_pair hw, decode_infer_t, decode_infer_ts_walkstar s l hw] <;> intros <;> rfl
  | Infer_Tuvar v =>
    rw [encode_infer_t, walkstar1 s _ hw]
    simp only
    rw [cvwalk_rwt s v h.2 hw]
    cases cvwalk s v <;> simp [encode_infer_t, Aux.M3PartA.walkstar_const hw, Aux.M3PartA.walkstar_pair hw, decode_infer_t, decode_infer_ts_walkstar s _ hw] <;> intros <;> rfl

/- HOL4: wfs (sp2fm (map encode_infer_t s)) ⇒
  ∀t. walkstar (sp2fm (map encode_infer_t s)) t = case walk (sp2fm (map encode_infer_t s)) t of Pair a b => Pair (walkstar (sp2fm (map encode_infer_t s)) a) (walkstar (sp2fm (map encode_infer_t s)) b) | u => u -/
theorem walkstar_def' (s : spt infer_t.infer_t) :
    subst.wfs (fmsp.sp2fm (sptree.map encode_infer_t s)) →
      (∀ t,
        walkstar.walkstar (fmsp.sp2fm (sptree.map encode_infer_t s)) t =
          (match walk.walk (fmsp.sp2fm (sptree.map encode_infer_t s)) t with
          | term.Pair a b =>
            term.Pair (walkstar.walkstar (fmsp.sp2fm (sptree.map encode_infer_t s)) a)
              (walkstar.walkstar (fmsp.sp2fm (sptree.map encode_infer_t s)) b)
          | u => u)) := by
  intro hw t
  rw [Aux.M3PartA.walkstar_eq hw]
  cases walk.walk _ t <;> rfl

/- HOL4: wfs (sp2fm (map encode_infer_t s)) ⇒
  ∀v t2 t1 c.
  (walkstar (sp2fm (map encode_infer_t s)) (Var v) = (case vwalk (sp2fm (map encode_infer_t s)) v of Pair a b => Pair (walkstar (sp2fm (map encode_infer_t s)) a) (walkstar (sp2fm (map encode_infer_t s)) b) | u => u)) ∧ (walkstar (sp2fm (map encode_infer_t s)) (Pair t1 t2) = Pair (walkstar (sp2fm (map encode_infer_t s)) t1) (walkstar (sp2fm (map encode_infer_t s)) t2)) ∧ (walkstar (sp2fm (map encode_infer_t s)) (Const c) = Const c) -/
theorem walkstar_thm' (s : spt infer_t.infer_t) :
    subst.wfs (fmsp.sp2fm (sptree.map encode_infer_t s)) →
      ∀ (v : Nat) (t2 t1 : term.term atom) (c : atom),
        walkstar.walkstar (fmsp.sp2fm (sptree.map encode_infer_t s)) (term.Var v) =
            (match walk.vwalk (fmsp.sp2fm (sptree.map encode_infer_t s)) v with
            | term.Pair a b =>
              term.Pair (walkstar.walkstar (fmsp.sp2fm (sptree.map encode_infer_t s)) a)
                (walkstar.walkstar (fmsp.sp2fm (sptree.map encode_infer_t s)) b)
            | u => u) ∧
          walkstar.walkstar (fmsp.sp2fm (sptree.map encode_infer_t s)) (term.Pair t1 t2) =
              term.Pair (walkstar.walkstar (fmsp.sp2fm (sptree.map encode_infer_t s)) t1)
                (walkstar.walkstar (fmsp.sp2fm (sptree.map encode_infer_t s)) t2) ∧
            walkstar.walkstar (fmsp.sp2fm (sptree.map encode_infer_t s)) (term.Const c) = term.Const c := by
  intro hw v a b c
  refine ⟨?_, Aux.M3PartA.walkstar_pair hw _ _, Aux.M3PartA.walkstar_const hw _⟩
  rw [walkstar_def' s hw]
  rfl

/- HOL4: f (infer_t_CASE it tvf taf tuf) =
  infer_t_CASE it (f o tvf) (λl n. f (taf l n)) (f o tuf) -/
theorem infer_t_CASE_RAND {α β : Type} (f : α → β) (it : infer_t.infer_t) (tvf : Nat → α)
    (taf : List infer_t.infer_t → Nat → α) (tuf : Nat → α) :
    f (infer_t.infer_t_CASE it tvf taf tuf) =
      infer_t.infer_t_CASE it (f ∘ tvf) (fun l n => f (taf l n)) (f ∘ tuf) := by
  cases it <;> rfl

/- HOL4: cwfs s ∧ cunify s t1 t2 = SOME sx ⇒
  cwfs sx ∧ subspt s sx ∧ cwalkstar sx t1 = cwalkstar sx t2 -/
theorem cunify_unifier (s : spt infer_t.infer_t) (t1 t2 : infer_t.infer_t) (sx : spt infer_t.infer_t) :
    cwfs s ∧ cunify s t1 t2 = some sx → cwfs sx ∧ sptree.subspt s sx ∧ cwalkstar sx t1 = cwalkstar sx t2 := by
  rintro ⟨hw,hu⟩
  let enc := fun (sp : spt infer_t.infer_t) => o_f encode_infer_t (fmsp.sp2fm sp)
  have hf : subst.wfs (enc s) := by simpa [rmfmap.swfs,sp2fm_map] using hw.1
  have rel := substR_unify (enc s) s ⟨hf,hw.2,rfl⟩ _ t1 rfl _ t2 rfl
  rw [hu] at rel
  cases he : unifDef.unify (enc s) (encode_infer_t t1) (encode_infer_t t2) with
  | none => simp [he,OPTREL] at rel
  | some m =>
    simp only [he,OPTREL] at rel
    obtain ⟨_,_,rfl⟩ := rel
    have hs := (Aux.M3PartA.unify_properties _ _ _ _ hf he).2.1
    refine ⟨cunify_preserves_cwfs _ _ _ _ ⟨hw,hu⟩, Aux.M3PartA.subspt_of_lookup _ _ ?_,
      congrArg decode_infer_t (Aux.M3PartA.unifies_norm hf he)⟩
    intro k x hx
    have hh := (Aux.SUBMAP_iff _ _).1 hs k (encode_infer_t x) (by simp [enc,o_f,Aux.M3PartA.sp2fm_look,hx])
    cases h : sptree.lookup k sx <;> simp_all [o_f,Aux.M3PartA.sp2fm_look,encode_infer_t_11.1]

/- HOL4: sum_CASE (infer_t_CASE i vf af uf) lf rf =
  infer_t_CASE i (λv. sum_CASE (vf v) lf rf)
             (λl n. sum_CASE (af l n) lf rf)
             (λu. sum_CASE (uf u) lf rf) -/
theorem sum_CASE_infer_CASE {α β γ : Type} (i : infer_t.infer_t) (vf : Nat → α ⊕ β)
    (af : List infer_t.infer_t → Nat → α ⊕ β) (uf : Nat → α ⊕ β) (lf : α → γ) (rf : β → γ) :
    sum_CASE (infer_t.infer_t_CASE i vf af uf) lf rf =
      infer_t.infer_t_CASE i (fun v => sum_CASE (vf v) lf rf) (fun l n => sum_CASE (af l n) lf rf)
        (fun u => sum_CASE (uf u) lf rf) := by
  cases i <;> rfl

/- HOL4: ∀x y.
  (λn. cwfs s) x ∧ cvwalk_code s x = INL y ⇒ (λn. cwfs s) y -/
theorem cvwalk_preserves_precond (s : spt infer_t.infer_t) :
    ∀ x y, (fun n => cwfs s) x ∧ cvwalk_code s x = Sum.inl y → (fun n => cwfs s) y := by
  exact fun _ _ h => h.1

/- HOL4: ∀x y. (λn. cwfs s) x ∧ cvwalk_code s x = INL y ⇒ cvwalkR s y x -/
theorem cvwalk_ensures_decrease (s : spt infer_t.infer_t) :
    ∀ x y, (fun n => cwfs s) x ∧ cvwalk_code s x = Sum.inl y → cvwalkR s y x := by
  rintro x y ⟨_, he⟩
  unfold cvwalk_code at he
  cases h : sptree.lookup x s with
  | none => simp [h] at he
  | some t =>
    cases t <;> simp_all [cvwalkR, subst.vR, FLOOKUP, o_f, Aux.M3PartA.sp2fm_look, encode_infer_t, term.vars]

/- HOL4: ∀x. (λn. cwfs s) x ⇒ WF (cvwalkR s) -/
theorem WF_cvwalkR {α : Type} (s : spt infer_t.infer_t) :
    ∀ (x : α), (fun n => cwfs s) x → WF (cvwalkR s) := by
  intro _ hw
  have h := hw.1
  change subst.wfs (fmsp.sp2fm (sptree.map encode_infer_t s)) at h
  rwa [sp2fm_map] at h

/- HOL4: ∀x. (λn. cwfs s) x ⇒
      cvwalk s x = TAILCALL (cvwalk_code s) (cvwalk s) x -/
theorem cvwalk_tcallish (s : spt infer_t.infer_t) :
    ∀ x, (fun n => cwfs s) x → cvwalk s x = TAILCALL (cvwalk_code s) (cvwalk s) x := by
  intro x hw
  rw [cvwalk_thm s x ((Aux.M3PartA.wf_map _ _).2 hw.2) hw.1]
  unfold TAILCALL cvwalk_code
  cases sptree.lookup x s with
  | none => rfl
  | some t => cases t <;> rfl

/- HOL4: ∀x. (λn. cwfs s) x ⇒ cvwalk s x = TAILREC (cvwalk_code s) x -/
theorem cvwalk_cleaned (s : spt infer_t.infer_t) :
    ∀ x, (fun n => cwfs s) x → cvwalk s x = TAILREC (cvwalk_code s) x := by
  exact Aux.M3PartA.tailrec_correct (WF_cvwalkR s) (cvwalk_preserves_precond s) (cvwalk_ensures_decrease s) (cvwalk_tcallish s)

/- HOL4: (λn. cvwalk_code s n) = cvwalk_code s -/
theorem cvwalk_eta (s : spt infer_t.infer_t) :
    (fun n => cvwalk_code s n) = cvwalk_code s := by
  rfl

/- HOL4: ∀s n.
    tcvwalk s n =
    case lookup n s of
      NONE => Infer_Tuvar n
    | SOME (Infer_Tvar_db v9) => Infer_Tvar_db v9
    | SOME (Infer_Tapp l n) => Infer_Tapp l n
    | SOME (Infer_Tuvar u) => tcvwalk s u -/
theorem tcvwalk_thm :
    ∀ s n,
      tcvwalk s n =
        (match sptree.lookup n s with
        | none => infer_t.Infer_Tuvar n
        | some (infer_t.Infer_Tvar_db v9) => infer_t.Infer_Tvar_db v9
        | some (infer_t.Infer_Tapp l n) => infer_t.Infer_Tapp l n
        | some (infer_t.Infer_Tuvar u) => tcvwalk s u) := by
  intro s n
  rw [show tcvwalk s n = TAILCALL (cvwalk_code s) (tcvwalk s) n from (TAILREC_pick _).property _]
  unfold TAILCALL cvwalk_code
  cases sptree.lookup n s with
  | none => rfl
  | some t => cases t <;> rfl

/- HOL4: ∀x. cwfs s ⇒ cvwalk s x = tcvwalk s x -/
theorem tcvwalk_correct (s : spt infer_t.infer_t) :
    ∀ x, cwfs s → cvwalk s x = tcvwalk s x := by
  exact cvwalk_cleaned s

/- HOL4: ∀s it. cwfs s ⇒ cwalk s it = tcwalk s it -/
theorem tcwalk_correct :
    ∀ s it, cwfs s → cwalk s it = tcwalk s it := by
  intro s it h
  rw [cwalk_thm s it h]
  cases it <;> first | rfl | apply tcvwalk_correct _ _ h

/- HOL4: cocl s its n ⇔ EXISTS (λi. coc s i n) its -/
theorem cocl_EXISTS (s : spt infer_t.infer_t) (its : List infer_t.infer_t) (n : Nat) :
    cocl s its n ↔ EXISTS (fun i => coc s i n) its := by
  induction its <;> simp_all [cocl, EXISTS]

/- HOL4: cwfs s ⇒
  ((coc s it n ⇔ case cwalk s it of Infer_Tvar_db x => F | Infer_Tapp l n' => cocl s l n | Infer_Tuvar u => n = u) ∧
  (∀s n. cocl s [] n ⇔ F) ∧ ∀s i is n. cocl s (i::is) n ⇔ coc s i n ∨ cocl s is n) -/
theorem coc_thm' (s : spt infer_t.infer_t) (it : infer_t.infer_t) (n : Nat) :
    cwfs s →
      (coc s it n ↔
          (match cwalk s it with
          | infer_t.Infer_Tvar_db x => False
          | infer_t.Infer_Tapp l n' => cocl s l n
          | infer_t.Infer_Tuvar u => n = u)) ∧
        (∀ s n, cocl s [] n ↔ False) ∧ (∀ s i «is» n, cocl s (i :: «is») n ↔ coc s i n ∨ cocl s «is» n) := by
  intro h
  refine ⟨?_, fun _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl⟩
  rw [coc_thm _ _ _ h]
  cases cwalk s it <;> simp [cocl_EXISTS]

/- HOL4: contify k (infer_t_CASE it cf af uf) =
  contify (λit. case it of Infer_Tvar_db c => contify k (cf c)
                          | Infer_Tapp l n => contify k (af l n)
                          | Infer_Tuvar v => contify k (uf v))
          it -/
theorem contify_infer_case {α β : Type} (k : α → β) (it : infer_t.infer_t) (cf : Nat → α)
    (af : List infer_t.infer_t → Nat → α) (uf : Nat → α) :
    cps.contify k (infer_t.infer_t_CASE it cf af uf) =
      cps.contify
        (fun it =>
          (match it with
          | infer_t.Infer_Tvar_db c => cps.contify k (cf c)
          | infer_t.Infer_Tapp l n => cps.contify k (af l n)
          | infer_t.Infer_Tuvar v => cps.contify k (uf v)))
        it := by
  cases it <;> rfl

/- HOL4: cwfs s ⇒
  (kcoc s it n k =
  case cwalk s it of Infer_Tvar_db c => k F | Infer_Tapp l n' => kcocl s l n k | Infer_Tuvar v => k (n = v)) -/
theorem kcoc_thm {α : Type} (s : spt infer_t.infer_t) (it : infer_t.infer_t) (n : Nat) (k : Prop → α) :
    cwfs s →
      kcoc s it n k =
        (match cwalk s it with
        | infer_t.Infer_Tvar_db c => k False
        | infer_t.Infer_Tapp l n' => kcocl s l n k
        | infer_t.Infer_Tuvar v => k (n = v)) := by
  intro h
  unfold kcoc cps.cwc
  rw [propext ((coc_thm' s it n h).1)]
  cases cwalk s it <;> rfl

/- HOL4: cwc (bool$\/ b) k = if b then k (K T) else k I -/
theorem cwc_OR {α : Type} (b : Prop) (k : (Prop → Prop) → α) :
    cps.cwc (Or b) k = (if b then k (K True) else k I) := by
  by_cases h : b
  · have he : Or b = K True := funext fun p => propext (by simp [K, h])
    unfold cps.cwc
    rw [he]
    simp [h]
  · have he : Or b = I := funext fun p => propext (by simp [I, h])
    unfold cps.cwc
    rw [he]
    simp [h]

/- HOL4: kcocl s t n (λx. y) = y -/
theorem kcocl_Ky {α : Type} (s : spt infer_t.infer_t) (t : List infer_t.infer_t) (n : Nat) (y : α) :
    kcocl s t n (fun x => y) = y := by
  rfl

/- HOL4: kcocl s its n k = case its of [] => k F | h::t => kcoc s h n (λxk. if xk then k T else kcocl s t n k) -/
theorem kcocl_thm {α : Type} (s : spt infer_t.infer_t) (its : List infer_t.infer_t) (n : Nat)
    (k : Prop → α) :
    kcocl s its n k =
      (match its with
      | [] => k False
      | h :: t => kcoc s h n (fun xk => (if xk then k True else kcocl s t n k))) := by
  cases its with
  | nil => rfl
  | cons h t => by_cases hp : coc s h n <;> simp [kcoc, kcocl, cps.cwc, cocl, hp]

/- HOL4: apply_kcockont s n ts T = T -/
theorem apply_kcockontT (s : spt infer_t.infer_t) (n : Nat) (ts : kcockont) :
    kcocwl0 s n ts True ↔ True := by
  induction ts <;> simp_all [kcocwl0, apply_kcockont]

/- HOL4: (∀s n b. kcocwl0 s n [] b ⇔ b) ∧ ∀s n ts rest b. kcocwl0 s n (ts::rest) b ⇔ if b then T else dfkcocl s ts n rest -/
theorem apply_kcockont_thm :
    (∀ s n b, kcocwl0 s n [] b ↔ b) ∧
      (∀ s n ts rest b, kcocwl0 s n (ts :: rest) b ↔ (if b then True else dfkcocl s ts n rest)) := by
  refine ⟨fun _ _ _ => Iff.rfl, ?_⟩
  intro s n ts rest b
  by_cases h : b
  · simpa [kcocwl0, apply_kcockont, h] using (apply_kcockontT s n rest).mpr trivial
  · simp [kcocwl0, apply_kcockont, h, dfkcocl]

/- HOL4: cwfs s ⇒
  (dfkcoc s t n k ⇔
  case cwalk s t of
    Infer_Tvar_db c => kcocwl0 s n k F
  | Infer_Tapp l n' => dfkcocl s l n k
  | Infer_Tuvar v => kcocwl0 s n k (n = v)) -/
theorem dfkcoc_thm (s : spt infer_t.infer_t) (t : infer_t.infer_t) (n : Nat) (k : kcockont) :
    cwfs s →
      (dfkcoc s t n k ↔
        (match cwalk s t with
        | infer_t.Infer_Tvar_db c => kcocwl0 s n k False
        | infer_t.Infer_Tapp l n' => dfkcocl s l n k
        | infer_t.Infer_Tuvar v => kcocwl0 s n k (n = v))) := by
  intro h
  unfold dfkcoc
  rw [kcoc_thm s t n _ h]
  cases cwalk s t <;> rfl

/- HOL4: dfkcocl s ts n k ⇔ case ts of [] => kcocwl0 s n k F | h::t => dfkcoc s h n (t::k) -/
theorem dfkcocl_thm (s : spt infer_t.infer_t) (ts : List infer_t.infer_t) (n : Nat) (k : kcockont) :
    dfkcocl s ts n k ↔
      (match ts with
      | [] => kcocwl0 s n k False
      | h :: t => dfkcoc s h n (t :: k)) := by
  cases ts with
  | nil => rfl
  | cons h t => by_cases hp : coc s h n <;> simp [dfkcocl, dfkcoc, kcoc, kcocl, kcocwl0, cps.cwc, cocl, apply_kcockont, hp]

/- HOL4: apply_kcockont s n ([] :: k) = apply_kcockont s n k -/
theorem apply_kcockont_HDNIL (s : spt infer_t.infer_t) (n : Nat) (k : List (List infer_t.infer_t)) :
    kcocwl0 s n ([] :: k) = kcocwl0 s n k := by
  funext b
  by_cases h : b <;> simp [kcocwl0, apply_kcockont, kcocl, cps.cwc, cocl, h]

/- HOL4: dfkcocl s ts n ([] :: k) = dfkcocl s ts n k -/
theorem dfkcocl_HDNIL (s : spt infer_t.infer_t) (ts : List infer_t.infer_t) (n : Nat)
    (k : List (List infer_t.infer_t)) :
    dfkcocl s ts n ([] :: k) ↔ dfkcocl s ts n k := by
  change kcocl s ts n (kcocwl0 s n ([] :: k)) ↔ _
  rw [apply_kcockont_HDNIL]
  rfl

/- HOL4: dfkcocl s ts n k = apply_kcockont s n (ts :: k) F -/
theorem dfkcocl_removed (s : spt infer_t.infer_t) (ts : List infer_t.infer_t) (n : Nat) (k : kcockont) :
    dfkcocl s ts n k ↔ kcocwl0 s n (ts :: k) False := by
  simp [kcocwl0, apply_kcockont, dfkcocl]

/- HOL4: dfkcocl s ts n k ⇔ case ts of [] => kcocwl0 s n k F | h::t => dfkcoc s h n (t::k) -/
theorem dfkcocl_nonrecursive0 (s : spt infer_t.infer_t) (ts : List infer_t.infer_t) (n : Nat)
    (k : kcockont) :
    dfkcocl s ts n k ↔
      (match ts with
      | [] => kcocwl0 s n k False
      | h :: t => dfkcoc s h n (t :: k)) := by
  exact dfkcocl_thm ..

/- HOL4: cwfs s ⇒
  (dfkcocl s ts n k ⇔
  case ts of
    [] => kcocwl0 s n k F
  | h::t =>
    case cwalk s h of
      Infer_Tvar_db c => kcocwl0 s n (t::k) F
    | Infer_Tapp l n' => kcocwl0 s n (l::t::k) F
    | Infer_Tuvar v => kcocwl0 s n (t::k) (n = v)) -/
theorem dfkcocl_nonrecursive (s : spt infer_t.infer_t) (ts : List infer_t.infer_t) (n : Nat) (k : kcockont) :
    cwfs s →
      (dfkcocl s ts n k ↔
        (match ts with
        | [] => kcocwl0 s n k False
        | h :: t =>
          (match cwalk s h with
          | infer_t.Infer_Tvar_db c => kcocwl0 s n (t :: k) False
          | infer_t.Infer_Tapp l n' => kcocwl0 s n (l :: t :: k) False
          | infer_t.Infer_Tuvar v => kcocwl0 s n (t :: k) (n = v)))) := by
  intro h
  rw [dfkcocl_thm]
  cases ts with
  | nil => rfl
  | cons a l =>
    simp only
    rw [dfkcoc_thm s a n _ h]
    cases cwalk s a <;> first | rfl | apply dfkcocl_removed

/- HOL4: cwfs s ⇒
  ((∀s n b. kcocwl0 s n [] b ⇔ b) ∧
  ∀ts rest n b.
    kcocwl0 s n (ts::rest) b ⇔
    if b then T
    else
      case ts of
        [] => kcocwl0 s n rest F
      | h::t =>
        case cwalk s h of
          Infer_Tvar_db c => kcocwl0 s n (t::rest) F
        | Infer_Tapp l n' => kcocwl0 s n (l::t::rest) F
        | Infer_Tuvar v => kcocwl0 s n (t::rest) (n = v)) -/
theorem kcocwl0_thm (s : spt infer_t.infer_t) :
    cwfs s →
      (∀ s n b, kcocwl0 s n [] b ↔ b) ∧
        (∀ ts rest n b,
          kcocwl0 s n (ts :: rest) b ↔
            (if b then True
            else
              (match ts with
              | [] => kcocwl0 s n rest False
              | h :: t =>
                (match cwalk s h with
                | infer_t.Infer_Tvar_db c => kcocwl0 s n (t :: rest) False
                | infer_t.Infer_Tapp l n' => kcocwl0 s n (l :: t :: rest) False
                | infer_t.Infer_Tuvar v => kcocwl0 s n (t :: rest) (n = v))))) := by
  intro h
  refine ⟨apply_kcockont_thm.1, ?_⟩
  intro ts rest n b
  rw [apply_kcockont_thm.2, propext (dfkcocl_nonrecursive s ts n rest h)]

/- HOL4: kcocwl0 s n ts b = if b then T else kcocwl s n ts -/
theorem kcocwl0_varcheck (s : spt infer_t.infer_t) (n : Nat) (ts : kcockont) (b : Prop) :
    kcocwl0 s n ts b ↔ (if b then True else kcocwl s n ts) := by
  by_cases h : b <;> simp [h, apply_kcockontT, kcocwl]

/- HOL4: cwfs s ⇒
  ((∀s' n. kcocwl s' n [] ⇔ F) ∧
  ∀ts rest n.
    kcocwl s n (ts::rest) ⇔
    case ts of
      [] => kcocwl s n rest
    | h::t =>
      case tcwalk s h of
        Infer_Tvar_db c => kcocwl s n (t::rest)
      | Infer_Tapp l n' => kcocwl s n (l::t::rest)
      | Infer_Tuvar v => if n = v then T else kcocwl s n (t::rest)) -/
theorem kcocwl_thm (s : spt infer_t.infer_t) :
    cwfs s →
      (∀ s' n, kcocwl s' n [] ↔ False) ∧
        (∀ ts rest n,
          kcocwl s n (ts :: rest) ↔
            (match ts with
            | [] => kcocwl s n rest
            | h :: t =>
              (match tcwalk s h with
              | infer_t.Infer_Tvar_db c => kcocwl s n (t :: rest)
              | infer_t.Infer_Tapp l n' => kcocwl s n (l :: t :: rest)
              | infer_t.Infer_Tuvar v => (if n = v then True else kcocwl s n (t :: rest))))) := by
  intro h
  refine ⟨fun _ _ => Iff.rfl, ?_⟩
  intro ts rest n
  rw [kcocwl, (kcocwl0_thm s h).2]
  simp only [if_false]
  cases ts with
  | nil => rfl
  | cons a l =>
    simp only [tcwalk_correct s a h]
    cases tcwalk s a with
    | Infer_Tvar_db => rfl
    | Infer_Tapp => rfl
    | Infer_Tuvar v =>
      by_cases he : n = v <;> simp [he, apply_kcockontT, kcocwl]

/- HOL4: ∀x y. (λts. cwfs s) x ∧ kcocwl_code s n x = INL y ⇒
        (λts. cwfs s) y -/
theorem kcocwl_preserves_precond (s : spt infer_t.infer_t) (n : Nat) :
    ∀ x y, (fun ts => cwfs s) x ∧ kcocwl_code s n x = Sum.inl y → (fun ts => cwfs s) y := by
  exact fun _ _ h => h.1

/- HOL4: cwfs s ⇒ WF (kcocwlR s n) -/
theorem WF_kcocwlR (s : spt infer_t.infer_t) (n : Nat) :
    cwfs s → WF (kcocwlR s n) := by
  intro hw
  exact Aux.M3PartA.hol_wf (InvImage.wf (fun ts : kcockont => (BAG_OF_LIST (ts.flatten.map encode_infer_t),ts.length))
    (Aux.M3PartA.wf_lex (Aux.M3PartA.wf_mlt1 (Aux.M3PartA.wf_walkstar_order hw.1)) Nat.lt_wfRel.wf))

/- HOL4: FINITE_BAG (FOLDR BAG_INSERT b xs) = FINITE_BAG b -/
theorem FINITE_BAG_FOLDR_INSERT {α : Type} (b : HOL.bag α) (xs : List α) :
    FINITE_BAG (FOLDR BAG_INSERT b xs) ↔ FINITE_BAG b := by
  constructor
  · induction xs with
    | nil => exact id
    | cons a xs ih => exact fun h => ih (Aux.M3PartA.finite_bag_tail a h)
  · exact Aux.M3PartA.finite_bag_fold xs b

/- HOL4: FOLDR BAG_INSERT b xs = BAG_UNION b (BAG_OF_LIST xs) -/
theorem FOLDR_BAG_INSERT_UNION {α : Type} (b : HOL.bag α) (xs : List α) :
    FOLDR BAG_INSERT b xs = BAG_UNION b (BAG_OF_LIST xs) := by
  exact Aux.M3PartA.bag_fold xs b

/- HOL4: BAG_IN e (BAG_OF_LIST xs) = MEM e xs -/
theorem BAG_IN_BAG_OF_LIST {α : Type} (e : α) (xs : List α) :
    BAG_IN e (BAG_OF_LIST xs) ↔ MEM e xs := by
  induction xs with
  | nil => simp [BAG_IN, BAG_OF_LIST, EMPTY_BAG, MEM]
  | cons a xs ih =>
    by_cases h : e = a <;> simp_all [BAG_IN, BAG_OF_LIST, BAG_INSERT, MEM]

/- HOL4: sum_CASE (list_CASE l n cf) lf rf =
  list_CASE l (sum_CASE n lf rf) (λh t. sum_CASE (cf h t) lf rf) -/
theorem sum_CASE_list_CASE {α β γ δ : Type} (l : List α) (n : Sum β γ) (cf : α → List α → β ⊕ γ)
    (lf : β → δ) (rf : γ → δ) :
    sum_CASE (list_CASE l n cf) lf rf = list_CASE l (sum_CASE n lf rf) (fun h t => sum_CASE (cf h t) lf rf) := by
  cases l <;> rfl

/- HOL4: walkstarR s t1 t2 ∧ walkstarR s t2 t3 ⇒ walkstarR s t1 t3 -/
theorem walkstarR_trans {α β : Type} (s : subst.subst α) (t1 t2 t3 : term.term β) :
    walkstar.walkstarR s t1 t2 ∧ walkstar.walkstarR s t2 t3 → walkstar.walkstarR s t1 t3 := by
  rintro ⟨h₁, h₂⟩
  rcases h₁ with h₁ | ⟨he₁,h₁⟩ <;> rcases h₂ with h₂ | ⟨he₂,h₂⟩
  · exact Or.inl (TC.step _ _ _ h₁ h₂)
  · exact Or.inl (he₂ ▸ h₁)
  · exact Or.inl (he₁ ▸ h₂)
  · exact Or.inr ⟨he₁.trans he₂,Nat.lt_trans h₁ h₂⟩

/- HOL4: (subterm t (Pair u v) ⇔ t = u ∨ t = v ∨ subterm t u ∨ subterm t v) ∧
  (subterm t (Var vnm) ⇔ F) ∧
  (subterm t (Const c) ⇔ F) -/
theorem subterm_thm {α : Type} (t u v : term.term α) (vnm : Nat) (c : α) :
    (subterm t (term.Pair u v) ↔ t = u ∨ t = v ∨ subterm t u ∨ subterm t v) ∧
      (subterm t (term.Var vnm) ↔ False) ∧ (subterm t (term.Const c) ↔ False) := by
  refine ⟨⟨?_,?_⟩, ?_, ?_⟩
  · intro h
    obtain ⟨a,b,he,h⟩ := Aux.M3PartA.subterm_cases h
    cases he
    exact h
  · rintro (rfl | rfl | h | h)
    · exact TC.base _ _ (Or.inl ⟨_,rfl⟩)
    · exact TC.base _ _ (Or.inr ⟨_,rfl⟩)
    · exact TC.step _ _ _ h (.base _ _ (Or.inl ⟨_,rfl⟩))
    · exact TC.step _ _ _ h (.base _ _ (Or.inr ⟨_,rfl⟩))
  all_goals constructor
  all_goals first | exact False.elim | (intro h; obtain ⟨a,b,e,_⟩ := Aux.M3PartA.subterm_cases h; cases e)

/- HOL4: ∀t u. subterm t u ⇒ pair_count t < pair_count u -/
theorem subterm_pair_count {α : Type} :
    ∀ (t : term.term α) u, subterm t u → term.pair_count t < term.pair_count u := by
  intro t u h
  induction h with
  | base x y h =>
    rcases h with ⟨z, rfl⟩ | ⟨z, rfl⟩ <;> simp [term.pair_count] <;> omega
  | step x y z _ _ ih₁ ih₂ => exact Nat.lt_trans ih₁ ih₂

/- HOL4: ~subterm t t -/
theorem subterm_REFL {α : Type} (t : term.term α) :
    ¬subterm t t := by
  intro h
  exact Nat.lt_irrefl _ (subterm_pair_count _ _ h)

/- HOL4: subterm t u ∧ subterm u v ⇒ subterm t v -/
theorem subterm_TRANS {α : Type} (t u v : term.term α) :
    subterm t u ∧ subterm u v → subterm t v := by
  exact fun h => TC.step _ _ _ h.1 h.2

/- HOL4: ∀t u. subterm t u ⇒ walkstarR s t u -/
theorem subterm_walkstarR {α β : Type} (s : subst.subst α) :
    ∀ (t : term.term β) u, subterm t u → walkstar.walkstarR s t u := by
  intro t u h
  induction h with
  | base x y he =>
    rcases he with ⟨z,rfl⟩ | ⟨z,rfl⟩
    · rcases Aux.M3PartA.mlt_add (R := TC (subst.vR s)) _ _ (Aux.M3PartA.finite_varb x) (Aux.M3PartA.finite_varb z) with h | h
      · exact Or.inr ⟨h, by change term.pair_count x < 1 + term.pair_count x + term.pair_count z; omega⟩
      · exact Or.inl h
    · have he : term.varb (term.Pair z x) = BAG_UNION (term.varb x) (term.varb z) := funext fun k => Nat.add_comm _ _
      rcases Aux.M3PartA.mlt_add (R := TC (subst.vR s)) _ _ (Aux.M3PartA.finite_varb x) (Aux.M3PartA.finite_varb z) with h | h
      · exact Or.inr ⟨h.trans he.symm, by change term.pair_count x < 1 + term.pair_count z + term.pair_count x; omega⟩
      · exact Or.inl (by change mlt _ _ (term.varb (term.Pair z x)); rwa [he])
  | step _ _ _ _ _ ih₁ ih₂ => exact walkstarR_trans _ _ _ _ ⟨ih₁,ih₂⟩

/- HOL4: ∀i is. MEM i is ⇒ subterm (encode_infer_t i) (encode_infer_ts is) -/
theorem MEM_subterm_encode :
    ∀ i «is», MEM i «is» → subterm (encode_infer_t i) (encode_infer_ts «is») := by
  intro i l hm
  induction l with
  | nil => cases hm
  | cons h t ih =>
    simp only [MEM, List.mem_cons] at hm
    rw [encode_infer_ts]
    rcases hm with rfl | hmem
    · exact TC.base _ _ (Or.inl ⟨_,rfl⟩)
    · exact TC.step _ _ _ (ih hmem) (TC.base _ _ (Or.inr ⟨_,rfl⟩))

/- HOL4: cwfs s ∧ tcwalk s i = Infer_Tapp is nm ∧ MEM i0 is ⇒
  walkstarR (sp2fm (map encode_infer_t s))
            (encode_infer_t i0)
            (encode_infer_t i) -/
theorem walkstar_opth (s : spt infer_t.infer_t) (i : infer_t.infer_t) («is» : List infer_t.infer_t)
    (nm : typeSystem.type_ident) (i0 : infer_t.infer_t) :
    cwfs s ∧ tcwalk s i = infer_t.Infer_Tapp «is» nm ∧ MEM i0 «is» →
      walkstar.walkstarR (fmsp.sp2fm (sptree.map encode_infer_t s)) (encode_infer_t i0) (encode_infer_t i) := by
  rintro ⟨hw,he,hm⟩
  let m := o_f encode_infer_t (fmsp.sp2fm s)
  have hf : subst.wfs m := by simpa [m,rmfmap.swfs,sp2fm_map] using hw.1
  have hs : subterm (encode_infer_t i0) (encode_infer_t (.Infer_Tapp «is» nm)) :=
    .step _ _ _ (.step _ _ _ (MEM_subterm_encode _ _ hm) (.base _ _ (Or.inr ⟨_,rfl⟩))) (.base _ _ (Or.inr ⟨_,rfl⟩))
  rw [sp2fm_map]
  have hr := subterm_walkstarR m _ _ hs
  cases i with
  | Infer_Tvar_db => cases he
  | Infer_Tapp args c => cases he; exact hr
  | Infer_Tuvar v =>
    have hv := cvwalk_rwt s v hw.2 hf
    rw [tcvwalk_correct s v hw] at hv
    change tcvwalk s v = _ at he
    rw [he] at hv
    exact walkstarR_trans m _ _ _ ⟨hr,Aux.M3PartA.vwalk_pair_rel hf v _ _ hv⟩

/- HOL4: ∀x y. (λv. cwfs s) x ∧ kcocwl_code s n x = INL y ⇒
        kcocwlR s n y x -/
theorem kcocwl_ensures_decrease (s : spt infer_t.infer_t) (n : Nat) :
    ∀ x y, (fun v => cwfs s) x ∧ kcocwl_code s n x = Sum.inl y → kcocwlR s n y x := by
  rintro (_ | ⟨l,rest⟩) y ⟨hw,he⟩
  · cases he
  cases l with
  | nil =>
    cases he
    exact Or.inr ⟨rfl, Nat.lt_succ_self _⟩
  | cons a ts =>
    let tail := (ts ++ rest.flatten).map encode_infer_t
    have hf := Aux.M3PartA.finite_bag_fold tail EMPTY_BAG Aux.M3PartA.finite_bag_nil
    have drop : kcocwlR s n (ts :: rest) ((a :: ts) :: rest) := by
      apply Or.inl
      simpa only [BAG_OF_LIST,List.foldr_nil,show ∀ b : bag (term.term atom), BAG_UNION EMPTY_BAG b = b from fun _ => funext fun _ => Nat.zero_add _]
        using (Aux.M3PartA.replace_bag (R := walkstar.walkstarR (fmsp.sp2fm (sptree.map encode_infer_t s)))
          (encode_infer_t a) _ hf [] (by simp))
    cases ht : tcwalk s a with
    | Infer_Tvar_db c => simp [kcocwl_code,ht] at he; subst y; exact drop
    | Infer_Tuvar v => by_cases h : n = v <;> simp [kcocwl_code,ht,h] at he; subst y; exact drop
    | Infer_Tapp args c =>
      simp [kcocwl_code,ht] at he
      subst y
      apply Or.inl
      change mlt1 _ (BAG_OF_LIST ((args ++ (ts ++ rest.flatten)).map encode_infer_t)) (BAG_INSERT _ (BAG_OF_LIST tail))
      rw [List.map_append,Aux.M3PartA.bag_append]
      apply Aux.M3PartA.replace_bag _ _ hf
      intro x hx
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      exact walkstar_opth _ _ _ _ _ ⟨hw,ht,hi⟩

/- HOL4: ∀x. (λv. cwfs s) x ⇒
      kcocwl s n x = TAILCALL (kcocwl_code s n) (kcocwl s n) x -/
theorem kcocwl_tcallish (s : spt infer_t.infer_t) (n : Nat) :
    ∀ x, (fun v => cwfs s) x → (kcocwl s n x ↔ TAILCALL (kcocwl_code s n) (kcocwl s n) x) := by
  intro ts hw
  cases ts with
  | nil => rfl
  | cons l rest =>
    rw [(kcocwl_thm s hw).2]
    cases l with
    | nil => rfl
    | cons a l =>
      simp only [kcocwl_code, TAILCALL]
      cases tcwalk s a <;> simp <;> split <;> simp_all

/- HOL4: ∀x. (λv. cwfs s) x ⇒ kcocwl s n x = TAILREC (kcocwl_code s n) x -/
theorem kcocwl_cleaned (s : spt infer_t.infer_t) (n : Nat) :
    ∀ x, (fun v => cwfs s) x → (kcocwl s n x ↔ TAILREC (kcocwl_code s n) x) := by
  intro x h
  exact Iff.of_eq (Aux.M3PartA.tailrec_correct (fun _ hw => WF_kcocwlR s n hw)
    (kcocwl_preserves_precond s n) (kcocwl_ensures_decrease s n) (fun z hz => propext (kcocwl_tcallish s n z hz)) x h)

/- HOL4: ∀x. cwfs s ⇒ (kcocwl s n x ⇔ tcocwl s n x) -/
theorem tcocwl_correct0 (s : spt infer_t.infer_t) (n : Nat) :
    ∀ x, cwfs s → (kcocwl s n x ↔ tcocwl s n x) := by
  exact kcocwl_cleaned s n

/- HOL4: cwfs s ⇒ cocl s ts n = tcocwl s n [ts] -/
theorem tcocwl_correct (s : spt infer_t.infer_t) (ts : List infer_t.infer_t) (n : Nat) :
    cwfs s → (cocl s ts n ↔ tcocwl s n [ts]) := by
  intro h
  apply Iff.trans _ (tcocwl_correct0 s n [ts] h)
  simp [kcocwl, kcocwl0, apply_kcockont, kcocl, cps.cwc]

/- HOL4: p ∨ q ⇔ if p then T else q -/
theorem disj2cond (p q : Prop) :
    p ∨ q ↔ (if p then True else q) := by
  by_cases h : p <;> simp [h]

/- HOL4: ∀s n is.
    tcocwl s n is ⇔
    case is of
      [] => F
    | []::v2 => tcocwl s n v2
    | (h::t)::v2 =>
      case tcwalk s h of
        Infer_Tvar_db c => tcocwl s n (t::v2)
      | Infer_Tapp l n' => tcocwl s n (l::t::v2)
      | Infer_Tuvar v => if n = v then T else tcocwl s n (t::v2) -/
theorem tcocwl_thm :
    ∀ s n «is»,
      tcocwl s n «is» ↔
        (match «is» with
        | [] => False
        | [] :: v2 => tcocwl s n v2
        | (h :: t) :: v2 =>
          (match tcwalk s h with
          | infer_t.Infer_Tvar_db c => tcocwl s n (t :: v2)
          | infer_t.Infer_Tapp l n' => tcocwl s n (l :: t :: v2)
          | infer_t.Infer_Tuvar v => (if n = v then True else tcocwl s n (t :: v2)))) := by
  intro s n ts
  rw [show tcocwl s n ts = TAILCALL (kcocwl_code s n) (tcocwl s n) ts from (TAILREC_pick _).property _]
  cases ts with
  | nil => rfl
  | cons l rest =>
    cases l with
    | nil => rfl
    | cons a l =>
      simp only [TAILCALL, kcocwl_code]
      cases tcwalk s a <;> simp <;> split <;> simp_all

/- HOL4: MAP (cwalkstar s) l = cwalkstarl s l -/
theorem MAP_cwalkstar (s : spt infer_t.infer_t) (l : List infer_t.infer_t) :
    MAP (cwalkstar s) l = cwalkstarl s l := by
  induction l <;> simp_all [cwalkstarl, MAP]

/- HOL4: cwfs s ⇒
  (cwalkstar s it =
  (case it of
     Infer_Tvar_db c => Infer_Tvar_db c
   | Infer_Tapp l n => Infer_Tapp (cwalkstarl s l) n
   | Infer_Tuvar v =>
     case tcvwalk s v of
       Infer_Tvar_db x => Infer_Tvar_db x
     | Infer_Tapp l n => Infer_Tapp (cwalkstarl s l) n
     | Infer_Tuvar v4 => Infer_Tuvar v4) ∧ (∀s. cwalkstarl s [] = []) ∧
  ∀s it its. cwalkstarl s (it::its) = cwalkstar s it::cwalkstarl s its) -/
theorem cwalkstar_thm' (s : spt infer_t.infer_t) (it : infer_t.infer_t) :
    cwfs s →
      cwalkstar s it =
          (match it with
          | infer_t.Infer_Tvar_db c => infer_t.Infer_Tvar_db c
          | infer_t.Infer_Tapp l n => infer_t.Infer_Tapp (cwalkstarl s l) n
          | infer_t.Infer_Tuvar v =>
            (match tcvwalk s v with
            | infer_t.Infer_Tvar_db x => infer_t.Infer_Tvar_db x
            | infer_t.Infer_Tapp l n => infer_t.Infer_Tapp (cwalkstarl s l) n
            | infer_t.Infer_Tuvar v4 => infer_t.Infer_Tuvar v4)) ∧
        (∀ s, cwalkstarl s [] = []) ∧
          (∀ s it its, cwalkstarl s (it :: its) = cwalkstar s it :: cwalkstarl s its) := by
  intro h
  refine ⟨?_, fun _ => rfl, fun _ _ _ => rfl⟩
  rw [cwalkstar_thm s it h]
  cases it <;> simp [MAP_cwalkstar, tcvwalk_correct s _ h]
  

/- HOL4: cwfs s ⇒
  (kcwalkstar s it k =
  case it of
    Infer_Tvar_db c => k (Infer_Tvar_db c)
  | Infer_Tapp l n => kcwalkstarl s l (λxk. k (Infer_Tapp xk n))
  | Infer_Tuvar v =>
    case tcvwalk s v of
      Infer_Tvar_db c => k (Infer_Tvar_db c)
    | Infer_Tapp l n => kcwalkstarl s l (λxk. k (Infer_Tapp xk n))
    | Infer_Tuvar v => k (Infer_Tuvar v)) -/
theorem kcwalkstar_thm {α : Type} (s : spt infer_t.infer_t) (it : infer_t.infer_t)
    (k : infer_t.infer_t → α) :
    cwfs s →
      kcwalkstar s it k =
        (match it with
        | infer_t.Infer_Tvar_db c => k (infer_t.Infer_Tvar_db c)
        | infer_t.Infer_Tapp l n => kcwalkstarl s l (fun xk => k (infer_t.Infer_Tapp xk n))
        | infer_t.Infer_Tuvar v =>
          (match tcvwalk s v with
          | infer_t.Infer_Tvar_db c => k (infer_t.Infer_Tvar_db c)
          | infer_t.Infer_Tapp l n => kcwalkstarl s l (fun xk => k (infer_t.Infer_Tapp xk n))
          | infer_t.Infer_Tuvar v => k (infer_t.Infer_Tuvar v))) := by
  intro h
  unfold kcwalkstar cps.cwc
  rw [(cwalkstar_thm' s it h).1]
  cases it with
  | Infer_Tvar_db => rfl
  | Infer_Tapp => rfl
  | Infer_Tuvar v => simp only; cases tcvwalk s v <;> rfl

/- HOL4: kcwalkstarl s its k = case its of [] => k [] | h::t => kcwalkstar s h (λxk. kcwalkstarl s t (λxk'. k (xk::xk'))) -/
theorem kcwalkstarl_thm0 {α : Type} (s : spt infer_t.infer_t) (its : List infer_t.infer_t)
    (k : List infer_t.infer_t → α) :
    kcwalkstarl s its k =
      (match its with
      | [] => k []
      | h :: t => kcwalkstar s h (fun xk => kcwalkstarl s t (fun xk' => k (xk :: xk')))) := by
  cases its <;> rfl

/- HOL4: cwfs s ⇒
  (kcwalkstarl s its k =
  case its of
    [] => k []
  | Infer_Tvar_db c::t => kcwalkstarl s t (λxk'. k (Infer_Tvar_db c::xk'))
  | Infer_Tapp l n::t => kcwalkstarl s l (λxk. kcwalkstarl s t (λxk'. k (Infer_Tapp xk n::xk')))
  | Infer_Tuvar v::t =>
    case tcvwalk s v of
      Infer_Tvar_db c => kcwalkstarl s t (λxk'. k (Infer_Tvar_db c::xk'))
    | Infer_Tapp l n => kcwalkstarl s l (λxk. kcwalkstarl s t (λxk'. k (Infer_Tapp xk n::xk')))
    | Infer_Tuvar v => kcwalkstarl s t (λxk'. k (Infer_Tuvar v::xk'))) -/
theorem kcwalkstarl_thm {α : Type} (s : spt infer_t.infer_t) (its : List infer_t.infer_t)
    (k : List infer_t.infer_t → α) :
    cwfs s →
      kcwalkstarl s its k =
        (match its with
        | [] => k []
        | infer_t.Infer_Tvar_db c :: t => kcwalkstarl s t (fun xk' => k (infer_t.Infer_Tvar_db c :: xk'))
        | infer_t.Infer_Tapp l n :: t =>
          kcwalkstarl s l (fun xk => kcwalkstarl s t (fun xk' => k (infer_t.Infer_Tapp xk n :: xk')))
        | infer_t.Infer_Tuvar v :: t =>
          (match tcvwalk s v with
          | infer_t.Infer_Tvar_db c => kcwalkstarl s t (fun xk' => k (infer_t.Infer_Tvar_db c :: xk'))
          | infer_t.Infer_Tapp l n =>
            kcwalkstarl s l (fun xk => kcwalkstarl s t (fun xk' => k (infer_t.Infer_Tapp xk n :: xk')))
          | infer_t.Infer_Tuvar v => kcwalkstarl s t (fun xk' => k (infer_t.Infer_Tuvar v :: xk')))) := by
  intro hw
  rw [kcwalkstarl_thm0]
  cases its with
  | nil => rfl
  | cons a l =>
    simp only
    rw [kcwalkstar_thm _ _ _ hw]
    cases a with
    | Infer_Tvar_db => rfl
    | Infer_Tapp => rfl
    | Infer_Tuvar v => cases tcvwalk s v <;> rfl

/- HOL4: ∀s n k its cits. apply_kclkont s (CONSk cits n::k) its = kcwalkstarl s cits (apply_kclkont s (APPk its n::k)) -/
theorem apply_kclkont5 :
    ∀ s n k its cits,
      apply_kclkont s (CONSk cits n :: k) its = kcwalkstarl s cits (apply_kclkont s (APPk its n :: k)) := by
  intros; rfl

/- HOL4: (∀s its. apply_kclkont s [] its = its) ∧
  (∀s n k its. apply_kclkont s (DBk n::k) its = apply_kclkont s k (Infer_Tvar_db n::its)) ∧
  (∀s n k its aits. apply_kclkont s (APPk aits n::k) its = apply_kclkont s k (Infer_Tapp aits n::its)) ∧
  (∀s n k its. apply_kclkont s (UVk n::k) its = apply_kclkont s k (Infer_Tuvar n::its)) ∧
  ∀s n k its cits. apply_kclkont s (CONSk cits n::k) its = dfkcwalkstarl s cits (APPk its n::k) -/
theorem apply_kclkont_thm :
    (∀ s its, apply_kclkont s [] its = its) ∧
      (∀ s n k its, apply_kclkont s (DBk n :: k) its = apply_kclkont s k (infer_t.Infer_Tvar_db n :: its)) ∧
        (∀ s n k its aits,
            apply_kclkont s (APPk aits n :: k) its = apply_kclkont s k (infer_t.Infer_Tapp aits n :: its)) ∧
          (∀ s n k its, apply_kclkont s (UVk n :: k) its = apply_kclkont s k (infer_t.Infer_Tuvar n :: its)) ∧
            (∀ s n k its cits, apply_kclkont s (CONSk cits n :: k) its = dfkcwalkstarl s cits (APPk its n :: k)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rfl

/- HOL4: cwfs s ⇒
  (dfkcwalkstarl s t k =
  case t of
    [] => apply_kclkont s k []
  | Infer_Tvar_db c::t => dfkcwalkstarl s t (DBk c::k)
  | Infer_Tapp l n::t => dfkcwalkstarl s l (CONSk t n::k)
  | Infer_Tuvar v::t =>
    case tcvwalk s v of
      Infer_Tvar_db c => dfkcwalkstarl s t (DBk c::k)
    | Infer_Tapp l n => dfkcwalkstarl s l (CONSk t n::k)
    | Infer_Tuvar v => dfkcwalkstarl s t (UVk v::k)) -/
theorem dfkcwalkstarl_thm (s : spt infer_t.infer_t) (t : List infer_t.infer_t) (k : List kclkont) :
    cwfs s →
      dfkcwalkstarl s t k =
        (match t with
        | [] => apply_kclkont s k []
        | infer_t.Infer_Tvar_db c :: t => dfkcwalkstarl s t (DBk c :: k)
        | infer_t.Infer_Tapp l n :: t => dfkcwalkstarl s l (CONSk t n :: k)
        | infer_t.Infer_Tuvar v :: t =>
          (match tcvwalk s v with
          | infer_t.Infer_Tvar_db c => dfkcwalkstarl s t (DBk c :: k)
          | infer_t.Infer_Tapp l n => dfkcwalkstarl s l (CONSk t n :: k)
          | infer_t.Infer_Tuvar v => dfkcwalkstarl s t (UVk v :: k))) := by
  intro hw
  unfold dfkcwalkstarl
  rw [kcwalkstarl_thm _ _ _ hw]
  cases t with
  | nil => rfl
  | cons a l =>
    cases a with
    | Infer_Tvar_db => rfl
    | Infer_Tapp => rfl
    | Infer_Tuvar v => cases tcvwalk s v <;> rfl

/- HOL4: cwfs s ⇒
  (kcwalkstarwl s v t k =
  if v then
    case k of
      [] => t
    | DBk n::k => kcwalkstarwl s T (Infer_Tvar_db n::t) k
    | APPk aits n'::k => kcwalkstarwl s T (Infer_Tapp aits n'::t) k
    | UVk n''::k => kcwalkstarwl s T (Infer_Tuvar n''::t) k
    | CONSk cits n'³'::k => kcwalkstarwl s F cits (APPk t n'³'::k)
  else
    case t of
      [] => kcwalkstarwl s T [] k
    | Infer_Tvar_db c::t => kcwalkstarwl s F t (DBk c::k)
    | Infer_Tapp l n::t => kcwalkstarwl s F l (CONSk t n::k)
    | Infer_Tuvar v::t =>
      case tcvwalk s v of
        Infer_Tvar_db c => kcwalkstarwl s F t (DBk c::k)
      | Infer_Tapp l n => kcwalkstarwl s F l (CONSk t n::k)
      | Infer_Tuvar v => kcwalkstarwl s F t (UVk v::k)) -/
theorem kcwalkstarwl_thm (s : spt infer_t.infer_t) (v : Prop) (t : List infer_t.infer_t) (k : List kclkont) :
    cwfs s →
      kcwalkstarwl s v t k =
        (if v then
          (match k with
          | [] => t
          | DBk n :: k => kcwalkstarwl s True (infer_t.Infer_Tvar_db n :: t) k
          | APPk aits n' :: k => kcwalkstarwl s True (infer_t.Infer_Tapp aits n' :: t) k
          | UVk n'' :: k => kcwalkstarwl s True (infer_t.Infer_Tuvar n'' :: t) k
          | CONSk cits n'₃' :: k => kcwalkstarwl s False cits (APPk t n'₃' :: k))
        else
          (match t with
          | [] => kcwalkstarwl s True [] k
          | infer_t.Infer_Tvar_db c :: t => kcwalkstarwl s False t (DBk c :: k)
          | infer_t.Infer_Tapp l n :: t => kcwalkstarwl s False l (CONSk t n :: k)
          | infer_t.Infer_Tuvar v :: t =>
            (match tcvwalk s v with
            | infer_t.Infer_Tvar_db c => kcwalkstarwl s False t (DBk c :: k)
            | infer_t.Infer_Tapp l n => kcwalkstarwl s False l (CONSk t n :: k)
            | infer_t.Infer_Tuvar v => kcwalkstarwl s False t (UVk v :: k)))) := by
  intro hw
  by_cases h : v
  · simp [kcwalkstarwl, h]
    cases k with
    | nil => rfl
    | cons a k => cases a <;> rfl
  · simp only [kcwalkstarwl, h, if_false, if_true]
    exact dfkcwalkstarl_thm s t k hw

/- HOL4: ∀s t k. dfkcwalkstarl s t k = kcwalkstarwl s F t k -/
theorem dfkcwalkstarl_removed :
    ∀ s t k, dfkcwalkstarl s t k = kcwalkstarwl s False t k := by
  intros
  simp [kcwalkstarwl]

/- HOL4: apply_kclkont s [] = I -/
theorem apply_kclkont_ID (s : spt infer_t.infer_t) :
    apply_kclkont s [] = I := by
  rfl

/- HOL4: cwalkstar s t = HD (dfkcwalkstarl s [t] []) -/
theorem cwalkstar_to_dfkcwalkstarl (s : spt infer_t.infer_t) (t : infer_t.infer_t) :
    cwalkstar s t = HD (dfkcwalkstarl s [t] []) := by
  rfl

/- HOL4: FINITE_BAG (star_kwork ks) -/
theorem FINITE_star_kwork (ks : List kclkont) :
    FINITE_BAG (star_kwork ks) := by
  induction ks with
  | nil => exact Aux.M3PartA.finite_bag_nil
  | cons a ks ih =>
    cases a <;> first | exact ih | exact Aux.M3PartA.finite_bag_add_list _ _ ih

/- HOL4: FINITE_BAG (star_workbag v its k) -/
theorem FINITE_star_workbag (v : Prop) (its : List infer_t.infer_t) (k : List kclkont) :
    FINITE_BAG (star_workbag v its k) := by
  unfold star_workbag
  split
  · exact FINITE_star_kwork _
  · exact Aux.M3PartA.finite_bag_add_list _ _ (FINITE_star_kwork _)

/- HOL4: cwfs s ⇒ WF (kcwalkstarwlR s) -/
theorem WF_kcwalkstarwlR (s : spt infer_t.infer_t) :
    cwfs s → WF (kcwalkstarwlR s) := by
  intro hw
  have hf : subst.wfs (o_f encode_infer_t (fmsp.sp2fm s)) := by simpa [rmfmap.swfs,sp2fm_map] using hw.1
  apply Aux.M3PartA.hol_wf
  unfold kcwalkstarwlR
  apply InvImage.wf
  exact Aux.M3PartA.wf_lex (Aux.M3PartA.wf_tc (Aux.M3PartA.wf_mlt1
    (InvImage.wf encode_infer_t (Aux.M3PartA.wf_walkstar_order hf))))
    (Aux.M3PartA.wf_lex Nat.lt_wfRel.wf (Aux.M3PartA.wf_lex (InvImage.wf (fun k => (FILTER isCONSk k).length) Nat.lt_wfRel.wf)
      (InvImage.wf (fun b : Prop => if b then 0 else 1) Nat.lt_wfRel.wf)))

/- HOL4: ∀x y. (λ(v,t,k). cwfs s) x ∧ kcwalkstarwl_code s x = INL y ⇒
        (λ(v,t,k). cwfs s) y -/
theorem kcwalkstarwl_preserves_precond (s : spt infer_t.infer_t) :
    ∀ x y,
      (fun
              | ⟨v, t, k⟩ => cwfs s)
            x ∧
          kcwalkstarwl_code s x = Sum.inl y →
        (fun
            | ⟨v, t, k⟩ => cwfs s)
          y := by
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h
  exact h.1

/- HOL4: ∀x y. (λ(v,its,k). cwfs s) x ∧ kcwalkstarwl_code s x = INL y ⇒
        kcwalkstarwlR s y x -/
theorem kcwalkstarwl_ensures_decrease (s : spt infer_t.infer_t) :
    ∀ x y,
      (fun
              | ⟨v, its, k⟩ => cwfs s)
            x ∧
          kcwalkstarwl_code s x = Sum.inl y →
        kcwalkstarwlR s y x := by
  rintro ⟨v,ts,k⟩ y ⟨hw,he⟩
  by_cases hv : v
  · have ev : v = True := propext ⟨fun _ => trivial,fun _ => hv⟩
    subst v
    cases k with
    | nil => simp [kcwalkstarwl_code] at he
    | cons c k =>
      cases c <;> simp [kcwalkstarwl_code] at he <;> subst y <;>
        simp [kcwalkstarwlR,inv_image,LEX,star_workbag,star_kwork,HOL.measure,FILTER,isCONSk]
  · have ev : v = False := propext ⟨hv,False.elim⟩
    subst v
    cases ts with
    | nil =>
      simp [kcwalkstarwl_code] at he
      subst y
      have hz : BAG_UNION EMPTY_BAG (star_kwork k) = star_kwork k :=
        funext fun _ => Nat.zero_add _
      simp [kcwalkstarwlR,inv_image,LEX,star_workbag,hz,HOL.measure]
    | cons a ts =>
      let b := BAG_UNION (BAG_OF_LIST ts) (star_kwork k)
      have hf : FINITE_BAG b := Aux.M3PartA.finite_bag_add_list _ _ (FINITE_star_kwork _)
      have hbig : BAG_UNION (BAG_OF_LIST (a :: ts)) (star_kwork k) = BAG_INSERT a b :=
        Aux.M3PartA.bag_insert_add _ _ _
      cases ht : tcwalk s a with
      | Infer_Tvar_db c | Infer_Tuvar c =>
        simp [kcwalkstarwl_code,ht] at he
        subst y
        apply Or.inl
        simpa only [star_workbag,if_false,star_kwork,hbig] using
          (Aux.M3PartA.mlt_insert (R := inv_image (walkstar.walkstarR (o_f encode_infer_t (fmsp.sp2fm s))) encode_infer_t) b hf a)
      | Infer_Tapp args c =>
        simp [kcwalkstarwl_code,ht] at he
        subst y
        apply Or.inl
        apply TC.base
        simp only [star_workbag,if_false,star_kwork,hbig]
        apply Aux.M3PartA.replace_bag _ _ hf
        intro x hx
        exact (by simpa [inv_image,sp2fm_map] using walkstar_opth _ _ _ _ _ ⟨hw,ht,hx⟩)

/- HOL4: sum_CASE (kclkont_CASE k dbf appf uvf consf) lf rf =
  kclkont_CASE k
               (λn. sum_CASE (dbf n) lf rf)
               (λits n. sum_CASE (appf its n) lf rf)
               (λn. sum_CASE (uvf n) lf rf)
               (λits n. sum_CASE (consf its n) lf rf) -/
theorem sum_CASE_wstarcont_CASE {α β γ : Type} (k : kclkont) (dbf : Nat → α ⊕ β)
    (appf : List infer_t.infer_t → Nat → α ⊕ β) (uvf : Nat → α ⊕ β)
    (consf : List infer_t.infer_t → Nat → α ⊕ β) (lf : α → γ) (rf : β → γ) :
    sum_CASE (kclkont_CASE k dbf appf uvf consf) lf rf =
      kclkont_CASE k (fun n => sum_CASE (dbf n) lf rf) (fun its n => sum_CASE (appf its n) lf rf)
        (fun n => sum_CASE (uvf n) lf rf) (fun its n => sum_CASE (consf its n) lf rf) := by
  cases k <;> rfl

/- HOL4: ∀x. (λ(v,its,k). cwfs s) x ⇒
      (λ(v,its,k). kcwalkstarwl s v its k) x =
      TAILCALL (kcwalkstarwl_code s) (λ(v,its,k). kcwalkstarwl s v its k) x -/
theorem kcwalkstarwl_tcallish (s : spt infer_t.infer_t) :
    ∀ x,
      (fun
            | ⟨v, its, k⟩ => cwfs s)
          x →
        (fun
              | ⟨v, its, k⟩ => kcwalkstarwl s v its k)
            x =
          TAILCALL (kcwalkstarwl_code s)
            (fun
              | ⟨v, its, k⟩ => kcwalkstarwl s v its k)
            x := by
  rintro ⟨v,t,k⟩ hw
  change kcwalkstarwl s v t k = _
  rw [kcwalkstarwl_thm _ _ _ _ hw]
  unfold TAILCALL kcwalkstarwl_code
  by_cases hv : v <;> simp only [hv, if_true, if_false]
  · cases k with
    | nil => rfl
    | cons a k => cases a <;> rfl
  · cases t with
    | nil => rfl
    | cons a l =>
      cases a <;> simp only [tcwalk] <;> first | rfl | (split <;> rfl)

/- HOL4: ∀x. (λ(v,its,k). cwfs s) x ⇒
      (λ(v,its,k). kcwalkstarwl s v its k) x = TAILREC (kcwalkstarwl_code s) x -/
theorem kcwalkstarwl_cleaned (s : spt infer_t.infer_t) :
    ∀ x,
      (fun
            | ⟨v, its, k⟩ => cwfs s)
          x →
        (fun
              | ⟨v, its, k⟩ => kcwalkstarwl s v its k)
            x =
          TAILREC (kcwalkstarwl_code s) x := by
  apply Aux.M3PartA.tailrec_correct _ (kcwalkstarwl_preserves_precond s) (kcwalkstarwl_ensures_decrease s) (kcwalkstarwl_tcallish s)
  rintro ⟨_,_,_⟩ h
  exact WF_kcwalkstarwlR s h

/- HOL4: (∀s k its.
     tcwalkstar_p2 s its k =
     case k of
       [] => its
     | DBk n::k => tcwalkstar_p2 s (Infer_Tvar_db n::its) k
     | APPk aits n'::k => tcwalkstar_p2 s (Infer_Tapp aits n'::its) k
     | UVk n''::k => tcwalkstar_p2 s (Infer_Tuvar n''::its) k
     | CONSk cits n'³'::k => tcwalkstar_p1 s cits (APPk its n'³'::k)) ∧
  ∀s k its.
    tcwalkstar_p1 s its k =
    case its of
      [] => tcwalkstar_p2 s [] k
    | Infer_Tvar_db c::t => tcwalkstar_p1 s t (DBk c::k)
    | Infer_Tapp l n::t => tcwalkstar_p1 s l (CONSk t n::k)
    | Infer_Tuvar v::t =>
      case tcvwalk s v of
        Infer_Tvar_db c => tcwalkstar_p1 s t (DBk c::k)
      | Infer_Tapp l n => tcwalkstar_p1 s l (CONSk t n::k)
      | Infer_Tuvar v => tcwalkstar_p1 s t (UVk v::k) -/
theorem tcwalkstarwl_thm :
    (∀ s k its,
        tcwalkstar_p2 s its k =
          (match k with
          | [] => its
          | DBk n :: k => tcwalkstar_p2 s (infer_t.Infer_Tvar_db n :: its) k
          | APPk aits n' :: k => tcwalkstar_p2 s (infer_t.Infer_Tapp aits n' :: its) k
          | UVk n'' :: k => tcwalkstar_p2 s (infer_t.Infer_Tuvar n'' :: its) k
          | CONSk cits n'₃' :: k => tcwalkstar_p1 s cits (APPk its n'₃' :: k))) ∧
      (∀ s k its,
        tcwalkstar_p1 s its k =
          (match its with
          | [] => tcwalkstar_p2 s [] k
          | infer_t.Infer_Tvar_db c :: t => tcwalkstar_p1 s t (DBk c :: k)
          | infer_t.Infer_Tapp l n :: t => tcwalkstar_p1 s l (CONSk t n :: k)
          | infer_t.Infer_Tuvar v :: t =>
            (match tcvwalk s v with
            | infer_t.Infer_Tvar_db c => tcwalkstar_p1 s t (DBk c :: k)
            | infer_t.Infer_Tapp l n => tcwalkstar_p1 s l (CONSk t n :: k)
            | infer_t.Infer_Tuvar v => tcwalkstar_p1 s t (UVk v :: k)))) := by
  constructor
  · intro s k ts
    rw [show tcwalkstar_p2 s ts k = TAILCALL (kcwalkstarwl_code s) (TAILREC (kcwalkstarwl_code s)) (True, ts, k) from (TAILREC_pick _).property _]
    cases k with
    | nil => simp [TAILCALL, kcwalkstarwl_code]
    | cons a k => cases a <;> simp [TAILCALL, kcwalkstarwl_code, tcwalkstar_p1, tcwalkstar_p2, tcwalkstarwl]
  · intro s k ts
    rw [show tcwalkstar_p1 s ts k = TAILCALL (kcwalkstarwl_code s) (TAILREC (kcwalkstarwl_code s)) (False, ts, k) from (TAILREC_pick _).property _]
    cases ts with
    | nil => simp [TAILCALL, kcwalkstarwl_code, tcwalkstar_p2, tcwalkstarwl]
    | cons a l =>
      cases a <;> simp [TAILCALL, kcwalkstarwl_code, tcwalk, tcwalkstar_p1, tcwalkstarwl]
      split <;> rfl

/- HOL4: ∀p_1 p_1' p_2. cwfs s ⇒ kcwalkstarwl s p_1 p_1' p_2 = tcwalkstarwl s p_1 p_1' p_2 -/
theorem tcwalkstarwl_correct0 (s : spt infer_t.infer_t) :
    ∀ p_1 p_1' p_2, cwfs s → kcwalkstarwl s p_1 p_1' p_2 = tcwalkstarwl s p_1 p_1' p_2 := by
  intro v ts k h
  exact kcwalkstarwl_cleaned s (v, ts, k) h

/- HOL4: cwfs s ⇒ cwalkstar s it = HD (tcwalkstar_p1 s [it] []) -/
theorem tcwalkstarwl_correct (s : spt infer_t.infer_t) (it : infer_t.infer_t) :
    cwfs s → cwalkstar s it = HD (tcwalkstar_p1 s [it] []) := by
  intro h
  rw [cwalkstar_to_dfkcwalkstarl, dfkcwalkstarl_removed, tcwalkstarwl_correct0 _ _ _ _ h]
  rfl

/- HOL4: cwfs s ⇒
  cunifyl s ts1 ts2 =
  case ts1 of
    [] => (case ts2 of [] => SOME s | v10::v11 => NONE)
  | t1::ts1 =>
    case ts2 of
      [] => NONE
    | t2::ts2 =>
      do
        s' <-
          case tcwalk s t1 of
            Infer_Tvar_db x =>
              (case tcwalk s t2 of
                 Infer_Tvar_db x' => if x = x' then SOME s else NONE
               | Infer_Tapp l n => NONE
               | Infer_Tuvar v42 => SOME (insert v42 (Infer_Tvar_db x) s))
          | Infer_Tapp l n =>
            (case tcwalk s t2 of
               Infer_Tvar_db x => NONE
             | Infer_Tapp l' n' => if n = n' then cunifyl s l l' else NONE
             | Infer_Tuvar v34 => if tcocwl s v34 [l] then NONE else SOME (insert v34 (Infer_Tapp l n) s))
          | Infer_Tuvar v1 =>
            case tcwalk s t2 of
              Infer_Tvar_db x => SOME (insert v1 (Infer_Tvar_db x) s)
            | Infer_Tapp l n => if tcocwl s v1 [l] then NONE else SOME (insert v1 (Infer_Tapp l n) s)
            | Infer_Tuvar v2 => if v1 = v2 then SOME s else SOME (insert v1 (Infer_Tuvar v2) s);
        cunifyl s' ts1 ts2
      od -/
theorem cunifyl_thm' (s : spt infer_t.infer_t) (ts1 ts2 : List infer_t.infer_t) :
    cwfs s →
      cunifyl s ts1 ts2 =
        (match ts1 with
        | [] =>
          (match ts2 with
          | [] => some s
          | v10 :: v11 => none)
        | t1 :: ts1 =>
          (match ts2 with
          | [] => none
          | t2 :: ts2 =>
            OPTION_BIND
              (match tcwalk s t1 with
              | infer_t.Infer_Tvar_db x =>
                (match tcwalk s t2 with
                | infer_t.Infer_Tvar_db x' => (if x = x' then some s else none)
                | infer_t.Infer_Tapp l n => none
                | infer_t.Infer_Tuvar v42 => some (sptree.insert v42 (infer_t.Infer_Tvar_db x) s))
              | infer_t.Infer_Tapp l n =>
                (match tcwalk s t2 with
                | infer_t.Infer_Tvar_db x => none
                | infer_t.Infer_Tapp l' n' => (if n = n' then cunifyl s l l' else none)
                | infer_t.Infer_Tuvar v34 =>
                  (if tcocwl s v34 [l] then none else some (sptree.insert v34 (infer_t.Infer_Tapp l n) s)))
              | infer_t.Infer_Tuvar v1 =>
                (match tcwalk s t2 with
                | infer_t.Infer_Tvar_db x => some (sptree.insert v1 (infer_t.Infer_Tvar_db x) s)
                | infer_t.Infer_Tapp l n =>
                  (if tcocwl s v1 [l] then none else some (sptree.insert v1 (infer_t.Infer_Tapp l n) s))
                | infer_t.Infer_Tuvar v2 =>
                  (if v1 = v2 then some s else some (sptree.insert v1 (infer_t.Infer_Tuvar v2) s))))
              (fun s' => cunifyl s' ts1 ts2))) := by
  intro hw
  cases ts1 with
  | nil => cases ts2 <;> first | apply cunifyl_NIL2 _ hw | apply cunifyl_NILCONS _ _ _ hw
  | cons a l =>
    cases ts2 with
    | nil => exact cunifyl_CONSNIL _ _ _ hw
    | cons b m =>
      rw [cunifyl_CONS2 _ _ _ _ _ hw, cunify_thm _ _ _ hw, tcwalk_correct _ _ hw, tcwalk_correct _ _ hw]
      simp only [← cocl_EXISTS, tcocwl_correct _ _ _ hw]

/- HOL4: cwfs s ⇒
  (kcunifyl s ts us k =
  case ts of
    [] => (case us of [] => k (SOME s) | h::t => k NONE)
  | h::t =>
    case us of
      [] => k NONE
    | h'::t' =>
      case tcwalk s h of
        Infer_Tvar_db c =>
          (case tcwalk s h' of
             Infer_Tvar_db c' => if c = c' then kcunifyl s t t' k else k NONE
           | Infer_Tapp l n => k NONE
           | Infer_Tuvar v => kcunifyl (insert v (Infer_Tvar_db c) s) t t' k)
      | Infer_Tapp l n =>
        (case tcwalk s h' of
           Infer_Tvar_db c => k NONE
         | Infer_Tapp l' n' =>
           if n = n' then kcunifyl s l l' (λov. case ov of NONE => k NONE | SOME x => kcunifyl x t t' k) else k NONE
         | Infer_Tuvar v => if tcocwl s v [l] then k NONE else kcunifyl (insert v (Infer_Tapp l n) s) t t' k)
      | Infer_Tuvar v =>
        case tcwalk s h' of
          Infer_Tvar_db c => kcunifyl (insert v (Infer_Tvar_db c) s) t t' k
        | Infer_Tapp l n => if tcocwl s v [l] then k NONE else kcunifyl (insert v (Infer_Tapp l n) s) t t' k
        | Infer_Tuvar v' => if v = v' then kcunifyl s t t' k else kcunifyl (insert v (Infer_Tuvar v') s) t t' k) -/
theorem kcunifyl_thm {α : Type} (s : spt infer_t.infer_t) (ts us : List infer_t.infer_t)
    (k : Option (spt infer_t.infer_t) → α) :
    cwfs s →
      kcunifyl s ts us k =
        (match ts with
        | [] =>
          (match us with
          | [] => k (some s)
          | h :: t => k none)
        | h :: t =>
          (match us with
          | [] => k none
          | h' :: t' =>
            (match tcwalk s h with
            | infer_t.Infer_Tvar_db c =>
              (match tcwalk s h' with
              | infer_t.Infer_Tvar_db c' => (if c = c' then kcunifyl s t t' k else k none)
              | infer_t.Infer_Tapp l n => k none
              | infer_t.Infer_Tuvar v => kcunifyl (sptree.insert v (infer_t.Infer_Tvar_db c) s) t t' k)
            | infer_t.Infer_Tapp l n =>
              (match tcwalk s h' with
              | infer_t.Infer_Tvar_db c => k none
              | infer_t.Infer_Tapp l' n' =>
                (if n = n' then
                  kcunifyl s l l'
                    (fun ov =>
                      (match ov with
                      | none => k none
                      | some x => kcunifyl x t t' k))
                else k none)
              | infer_t.Infer_Tuvar v =>
                (if tcocwl s v [l] then k none
                else kcunifyl (sptree.insert v (infer_t.Infer_Tapp l n) s) t t' k))
            | infer_t.Infer_Tuvar v =>
              (match tcwalk s h' with
              | infer_t.Infer_Tvar_db c => kcunifyl (sptree.insert v (infer_t.Infer_Tvar_db c) s) t t' k
              | infer_t.Infer_Tapp l n =>
                (if tcocwl s v [l] then k none
                else kcunifyl (sptree.insert v (infer_t.Infer_Tapp l n) s) t t' k)
              | infer_t.Infer_Tuvar v' =>
                (if v = v' then kcunifyl s t t' k
                else kcunifyl (sptree.insert v (infer_t.Infer_Tuvar v') s) t t' k))))) := by
  intro hw
  unfold kcunifyl cps.cwc
  rw [cunifyl_thm' s ts us hw]
  cases ts with
  | nil => cases us <;> rfl
  | cons a l =>
    cases us with
    | nil => rfl
    | cons b m =>
      simp only
      cases tcwalk s a <;> cases tcwalk s b <;> simp only
      all_goals repeat' split
      all_goals first | rfl | (unfold OPTION_BIND; split <;> simp_all)

/- HOL4: apply_cunifk k NONE = NONE -/
theorem apply_cunif_NONE (k : kcunifkont) :
    apply_cunifk k none = none := by
  induction k <;> simp_all [apply_cunifk]

/- HOL4: (λov. case ov of NONE => NONE | SOME x => dfkcunifyl x ts us k) =
  apply_cunifk ((ts,us)::k) -/
theorem abs_EQ_apply_cunifk (ts us : List infer_t.infer_t)
    (k : List (List infer_t.infer_t × List infer_t.infer_t)) :
    (fun ov =>
        (match ov with
        | none => none
        | some x => dfkcunifyl x ts us k)) =
      apply_cunifk ((ts, us) :: k) := by
  funext ov
  cases ov <;> simp [apply_cunifk, apply_cunif_NONE, dfkcunifyl]

/- HOL4: (∀x. apply_cunifk [] x = x) ∧ ∀us ts m k. apply_cunifk ((ts,us)::k) (SOME m) = dfkcunifyl m ts us k -/
theorem apply_cunifk_thm :
    (∀ x, apply_cunifk [] x = x) ∧ (∀ us ts m k, apply_cunifk ((ts, us) :: k) (some m) = dfkcunifyl m ts us k) := by
  exact ⟨fun _ => rfl, fun _ _ _ _ => rfl⟩

/- HOL4: cwfs s ⇒
  (dfkcunifyl s ts us k =
  case ts of
    [] => (case us of [] => apply_cunifk k (SOME s) | h::t => NONE)
  | h::t =>
    case us of
      [] => NONE
    | h'::t' =>
      case tcwalk s h of
        Infer_Tvar_db c =>
          (case tcwalk s h' of
             Infer_Tvar_db c' => if c = c' then apply_cunifk ((t,t')::k) (SOME s) else NONE
           | Infer_Tapp l n => NONE
           | Infer_Tuvar v => apply_cunifk ((t,t')::k) (SOME (insert v (Infer_Tvar_db c) s)))
      | Infer_Tapp l n =>
        (case tcwalk s h' of
           Infer_Tvar_db c => NONE
         | Infer_Tapp l' n' => if n = n' then apply_cunifk ((l,l')::(t,t')::k) (SOME s) else NONE
         | Infer_Tuvar v =>
           if tcocwl s v [l] then NONE else apply_cunifk ((t,t')::k) (SOME (insert v (Infer_Tapp l n) s)))
      | Infer_Tuvar v =>
        case tcwalk s h' of
          Infer_Tvar_db c => apply_cunifk ((t,t')::k) (SOME (insert v (Infer_Tvar_db c) s))
        | Infer_Tapp l n =>
          if tcocwl s v [l] then NONE else apply_cunifk ((t,t')::k) (SOME (insert v (Infer_Tapp l n) s))
        | Infer_Tuvar v' =>
          if v = v' then apply_cunifk ((t,t')::k) (SOME s)
          else apply_cunifk ((t,t')::k) (SOME (insert v (Infer_Tuvar v') s))) -/
theorem dfkcunifyl_thm (s : spt infer_t.infer_t) (ts us : List infer_t.infer_t) (k : kcunifkont) :
    cwfs s →
      dfkcunifyl s ts us k =
        (match ts with
        | [] =>
          (match us with
          | [] => apply_cunifk k (some s)
          | h :: t => none)
        | h :: t =>
          (match us with
          | [] => none
          | h' :: t' =>
            (match tcwalk s h with
            | infer_t.Infer_Tvar_db c =>
              (match tcwalk s h' with
              | infer_t.Infer_Tvar_db c' => (if c = c' then apply_cunifk ((t, t') :: k) (some s) else none)
              | infer_t.Infer_Tapp l n => none
              | infer_t.Infer_Tuvar v =>
                apply_cunifk ((t, t') :: k) (some (sptree.insert v (infer_t.Infer_Tvar_db c) s)))
            | infer_t.Infer_Tapp l n =>
              (match tcwalk s h' with
              | infer_t.Infer_Tvar_db c => none
              | infer_t.Infer_Tapp l' n' =>
                (if n = n' then apply_cunifk ((l, l') :: (t, t') :: k) (some s) else none)
              | infer_t.Infer_Tuvar v =>
                (if tcocwl s v [l] then none
                else apply_cunifk ((t, t') :: k) (some (sptree.insert v (infer_t.Infer_Tapp l n) s))))
            | infer_t.Infer_Tuvar v =>
              (match tcwalk s h' with
              | infer_t.Infer_Tvar_db c =>
                apply_cunifk ((t, t') :: k) (some (sptree.insert v (infer_t.Infer_Tvar_db c) s))
              | infer_t.Infer_Tapp l n =>
                (if tcocwl s v [l] then none
                else apply_cunifk ((t, t') :: k) (some (sptree.insert v (infer_t.Infer_Tapp l n) s)))
              | infer_t.Infer_Tuvar v' =>
                (if v = v' then apply_cunifk ((t, t') :: k) (some s)
                else apply_cunifk ((t, t') :: k) (some (sptree.insert v (infer_t.Infer_Tuvar v') s))))))) := by
  intro hw
  unfold dfkcunifyl
  rw [kcunifyl_thm s ts us _ hw]
  cases ts with
  | nil => cases us <;> simp [apply_cunif_NONE]
  | cons a l =>
    cases us with
    | nil => exact apply_cunif_NONE _
    | cons b m =>
      simp only
      cases tcwalk s a <;> cases tcwalk s b <;> simp only
      all_goals repeat' split
      all_goals first | rfl | apply apply_cunif_NONE | (simp [apply_cunifk, kcunifyl, cps.cwc]; try split <;> simp_all [apply_cunif_NONE,apply_cunifk,kcunifyl,cps.cwc])

/- HOL4: cwfs s ⇒
  (apply_cunifk [] x = x ∧
  apply_cunifk ((ts,us)::k) (SOME s) =
  case ts of
    [] => (case us of [] => apply_cunifk k (SOME s) | h::t => NONE)
  | h::t =>
    case us of
      [] => NONE
    | h'::t' =>
      case tcwalk s h of
        Infer_Tvar_db c =>
          (case tcwalk s h' of
             Infer_Tvar_db c' => if c = c' then apply_cunifk ((t,t')::k) (SOME s) else NONE
           | Infer_Tapp l n => NONE
           | Infer_Tuvar v => apply_cunifk ((t,t')::k) (SOME (insert v (Infer_Tvar_db c) s)))
      | Infer_Tapp l n =>
        (case tcwalk s h' of
           Infer_Tvar_db c => NONE
         | Infer_Tapp l' n' => if n = n' then apply_cunifk ((l,l')::(t,t')::k) (SOME s) else NONE
         | Infer_Tuvar v =>
           if tcocwl s v [l] then NONE else apply_cunifk ((t,t')::k) (SOME (insert v (Infer_Tapp l n) s)))
      | Infer_Tuvar v =>
        case tcwalk s h' of
          Infer_Tvar_db c => apply_cunifk ((t,t')::k) (SOME (insert v (Infer_Tvar_db c) s))
        | Infer_Tapp l n =>
          if tcocwl s v [l] then NONE else apply_cunifk ((t,t')::k) (SOME (insert v (Infer_Tapp l n) s))
        | Infer_Tuvar v' =>
          if v = v' then apply_cunifk ((t,t')::k) (SOME s)
          else apply_cunifk ((t,t')::k) (SOME (insert v (Infer_Tuvar v') s))) -/
theorem cunifywl0 (s : spt infer_t.infer_t) (x : Option (spt infer_t.infer_t))
    (ts us : List infer_t.infer_t) (k : List (List infer_t.infer_t × List infer_t.infer_t)) :
    cwfs s →
      apply_cunifk [] x = x ∧
        apply_cunifk ((ts, us) :: k) (some s) =
          (match ts with
          | [] =>
            (match us with
            | [] => apply_cunifk k (some s)
            | h :: t => none)
          | h :: t =>
            (match us with
            | [] => none
            | h' :: t' =>
              (match tcwalk s h with
              | infer_t.Infer_Tvar_db c =>
                (match tcwalk s h' with
                | infer_t.Infer_Tvar_db c' => (if c = c' then apply_cunifk ((t, t') :: k) (some s) else none)
                | infer_t.Infer_Tapp l n => none
                | infer_t.Infer_Tuvar v =>
                  apply_cunifk ((t, t') :: k) (some (sptree.insert v (infer_t.Infer_Tvar_db c) s)))
              | infer_t.Infer_Tapp l n =>
                (match tcwalk s h' with
                | infer_t.Infer_Tvar_db c => none
                | infer_t.Infer_Tapp l' n' =>
                  (if n = n' then apply_cunifk ((l, l') :: (t, t') :: k) (some s) else none)
                | infer_t.Infer_Tuvar v =>
                  (if tcocwl s v [l] then none
                  else apply_cunifk ((t, t') :: k) (some (sptree.insert v (infer_t.Infer_Tapp l n) s))))
              | infer_t.Infer_Tuvar v =>
                (match tcwalk s h' with
                | infer_t.Infer_Tvar_db c =>
                  apply_cunifk ((t, t') :: k) (some (sptree.insert v (infer_t.Infer_Tvar_db c) s))
                | infer_t.Infer_Tapp l n =>
                  (if tcocwl s v [l] then none
                  else apply_cunifk ((t, t') :: k) (some (sptree.insert v (infer_t.Infer_Tapp l n) s)))
                | infer_t.Infer_Tuvar v' =>
                  (if v = v' then apply_cunifk ((t, t') :: k) (some s)
                  else apply_cunifk ((t, t') :: k) (some (sptree.insert v (infer_t.Infer_Tuvar v') s))))))) := by
  intro h
  exact ⟨rfl, dfkcunifyl_thm s ts us k h⟩

/- HOL4: cwfs s ⇒
  (kcunifywl s [] = SOME s ∧
  kcunifywl s ((ts,us)::k) =
  case ts of
    [] => (case us of [] => kcunifywl s k | h::t => NONE)
  | h::t =>
    case us of
      [] => NONE
    | h'::t' =>
      case tcwalk s h of
        Infer_Tvar_db c =>
          (case tcwalk s h' of
             Infer_Tvar_db c' => if c = c' then kcunifywl s ((t,t')::k) else NONE
           | Infer_Tapp l n => NONE
           | Infer_Tuvar v => kcunifywl (insert v (Infer_Tvar_db c) s) ((t,t')::k))
      | Infer_Tapp l n =>
        (case tcwalk s h' of
           Infer_Tvar_db c => NONE
         | Infer_Tapp l' n' => if n = n' then kcunifywl s ((l,l')::(t,t')::k) else NONE
         | Infer_Tuvar v => if tcocwl s v [l] then NONE else kcunifywl (insert v (Infer_Tapp l n) s) ((t,t')::k))
      | Infer_Tuvar v =>
        case tcwalk s h' of
          Infer_Tvar_db c => kcunifywl (insert v (Infer_Tvar_db c) s) ((t,t')::k)
        | Infer_Tapp l n => if tcocwl s v [l] then NONE else kcunifywl (insert v (Infer_Tapp l n) s) ((t,t')::k)
        | Infer_Tuvar v' =>
          if v = v' then kcunifywl s ((t,t')::k) else kcunifywl (insert v (Infer_Tuvar v') s) ((t,t')::k)) -/
theorem kcunifywl_thm (s : spt infer_t.infer_t) (ts us : List infer_t.infer_t)
    (k : List (List infer_t.infer_t × List infer_t.infer_t)) :
    cwfs s →
      kcunifywl s [] = some s ∧
        kcunifywl s ((ts, us) :: k) =
          (match ts with
          | [] =>
            (match us with
            | [] => kcunifywl s k
            | h :: t => none)
          | h :: t =>
            (match us with
            | [] => none
            | h' :: t' =>
              (match tcwalk s h with
              | infer_t.Infer_Tvar_db c =>
                (match tcwalk s h' with
                | infer_t.Infer_Tvar_db c' => (if c = c' then kcunifywl s ((t, t') :: k) else none)
                | infer_t.Infer_Tapp l n => none
                | infer_t.Infer_Tuvar v =>
                  kcunifywl (sptree.insert v (infer_t.Infer_Tvar_db c) s) ((t, t') :: k))
              | infer_t.Infer_Tapp l n =>
                (match tcwalk s h' with
                | infer_t.Infer_Tvar_db c => none
                | infer_t.Infer_Tapp l' n' => (if n = n' then kcunifywl s ((l, l') :: (t, t') :: k) else none)
                | infer_t.Infer_Tuvar v =>
                  (if tcocwl s v [l] then none
                  else kcunifywl (sptree.insert v (infer_t.Infer_Tapp l n) s) ((t, t') :: k)))
              | infer_t.Infer_Tuvar v =>
                (match tcwalk s h' with
                | infer_t.Infer_Tvar_db c =>
                  kcunifywl (sptree.insert v (infer_t.Infer_Tvar_db c) s) ((t, t') :: k)
                | infer_t.Infer_Tapp l n =>
                  (if tcocwl s v [l] then none
                  else kcunifywl (sptree.insert v (infer_t.Infer_Tapp l n) s) ((t, t') :: k))
                | infer_t.Infer_Tuvar v' =>
                  (if v = v' then kcunifywl s ((t, t') :: k)
                  else kcunifywl (sptree.insert v (infer_t.Infer_Tuvar v') s) ((t, t') :: k)))))) := by
  intro h
  exact cunifywl0 s (some s) ts us k h

/- HOL4: ∀x. (λ(s,k). cwfs s) x ⇒
      (λ(s,k). kcunifywl s k) x =
      TAILCALL cunify_code (λ(s,k). kcunifywl s k) x -/
theorem kcunifywl_tcallish :
    ∀ x,
      (fun
            | ⟨s, k⟩ => cwfs s)
          x →
        (fun
              | ⟨s, k⟩ => kcunifywl s k)
            x =
          TAILCALL cunify_code
            (fun
              | ⟨s, k⟩ => kcunifywl s k)
            x := by
  rintro ⟨s, wl⟩ hw
  cases wl with
  | nil => rfl
  | cons p k =>
    rcases p with ⟨l,m⟩
    change kcunifywl s ((l,m)::k) = _
    rw [show kcunifywl s ((l,m)::k) = _ from (kcunifywl_thm s l m k hw).2]
    cases l with
    | nil => cases m <;> rfl
    | cons a l =>
      cases m with
      | nil => rfl
      | cons b m =>
        simp only [TAILCALL,cunify_code]
        cases tcwalk s a <;> cases tcwalk s b <;> simp only <;> first | rfl | (split <;> simp_all)

/- HOL4: FINITE (isvars ts) -/
theorem FINITE_isvars (ts : List infer_t.infer_t) :
    FINITE (isvars ts) := by
  induction ts with
  | nil => exact FINITE.empty
  | cons a l ih => exact Aux.M3PartA.finite_union (Aux.M3PartA.finite_vars _) ih

/- HOL4: FINITE (cplist_vars wl) -/
theorem FINITE_cplist_vars (wl : kcunifkont) :
    FINITE (cplist_vars wl) := by
  induction wl with
  | nil => exact FINITE.empty
  | cons p wl ih => cases p; exact Aux.M3PartA.finite_union (Aux.M3PartA.finite_union (FINITE_isvars _) (FINITE_isvars _)) ih

/- HOL4: ∀ps. FINITE_BAG (PFLAT ps) -/
theorem FINITE_BAG_PFLAT :
    ∀ ps, FINITE_BAG (PFLAT ps) := by
  intro ps
  induction ps with
  | nil => exact Aux.M3PartA.finite_bag_nil
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    exact Aux.M3PartA.finite_bag_add_list _ _ ih

/- HOL4: WF kcunifywlR -/
theorem WF_kcunifywlR :
    WF kcunifywlR := by
  let V := fun (p : spt infer_t.infer_t × kcunifkont) =>
    UNION (subst.substvars (o_f encode_infer_t (fmsp.sp2fm p.1))) (cplist_vars p.2)
  let O := fun (m : fmap Nat infer_t.infer_t) (p q : spt infer_t.infer_t × kcunifkont) =>
    if subst.wfs (o_f encode_infer_t m) then
      LEX (mlt (walkstar.walkstarR (o_f encode_infer_t m))) (· < ·)
        (PFLAT p.2,p.2.length) (PFLAT q.2,q.2.length) else False
  apply Aux.M3PartA.hol_wf
  apply Aux.M3PartA.wf_growing_map (fun p => fmsp.sp2fm p.1) V O
  · intro m
    by_cases hw : subst.wfs (o_f encode_infer_t m)
    · simp only [O,hw,if_true]
      exact InvImage.wf (fun p : spt infer_t.infer_t × kcunifkont => (PFLAT p.2,p.2.length))
        (Aux.M3PartA.wf_lex (Aux.M3PartA.wf_tc (Aux.M3PartA.wf_mlt1 (Aux.M3PartA.wf_walkstar_order hw))) Nat.lt_wfRel.wf)
    · exact ⟨fun _ => Acc.intro _ (fun _ h => False.elim (by simpa [O,hw] using h))⟩
  · intro p
    exact Aux.M3PartA.finite_union (Aux.M3PartA.finite_union (Aux.M3PartA.fdom_finite _)
      (Aux.M3PartA.finite_fmap_vars _)) (FINITE_cplist_vars _)
  · intro p x hx
    apply Or.inl
    apply Or.inl
    rwa [Aux.M3PartA.fdom_map]
  · rintro ⟨s,l⟩ ⟨t,k⟩ ⟨hw,_,hm,hv,ho⟩
    have hf : subst.wfs (o_f encode_infer_t (fmsp.sp2fm s)) := by simpa [rmfmap.swfs,sp2fm_map] using hw.1
    exact ⟨hm,hv,by simpa [O,hf,sp2fm_map] using ho⟩

/- HOL4: PFLAT ((l1,h2::t2)::rest) =
  BAG_INSERT (encode_infer_t h2) (PFLAT ((l1,t2)::rest)) -/
theorem PFLAT_CONS2 (l1 : List infer_t.infer_t) (h2 : infer_t.infer_t) (t2 : List infer_t.infer_t)
    (rest : List (List infer_t.infer_t × List infer_t.infer_t)) :
    PFLAT ((l1, h2 :: t2) :: rest) = BAG_INSERT (encode_infer_t h2) (PFLAT ((l1, t2) :: rest)) := by
  have splitBag (p q : List (term.term atom)) : BAG_OF_LIST (p ++ q) = BAG_UNION (BAG_OF_LIST q) (BAG_OF_LIST p) := by
    simpa only [BAG_OF_LIST, List.foldr_append] using Aux.M3PartA.bag_fold p (BAG_OF_LIST q)
  change BAG_UNION (BAG_OF_LIST ((l1 ++ h2 :: t2).map encode_infer_t)) (PFLAT rest) =
    BAG_INSERT _ (BAG_UNION (BAG_OF_LIST ((l1 ++ t2).map encode_infer_t)) (PFLAT rest))
  simp only [List.map_append, List.map_cons, splitBag]
  funext x
  by_cases h : x = encode_infer_t h2 <;> simp [BAG_INSERT, BAG_UNION, BAG_OF_LIST, h] <;> omega

/- HOL4: FINITE_BAG b ⇒
  mlt R b (BAG_INSERT x (BAG_INSERT y b)) -/
theorem mlt_BAG_INSERT2 {α : Type} (b : bag α) (R : α → α → Prop) (x y : α) :
    FINITE_BAG b → mlt R b (BAG_INSERT x (BAG_INSERT y b)) := by
  intro hb
  exact TC.step _ _ _ (Aux.M3PartA.mlt_insert b hb y)
    (Aux.M3PartA.mlt_insert _ (Aux.M3PartA.finite_bag_insert hb y) x)

/- HOL4: v ∉ domain s ∧ cwfs s ⇒ cwfs (insert v (Infer_Tvar_db c) s) -/
theorem cwfs_insert_tvar_db (v : Nat) (s : spt infer_t.infer_t) (c : Nat) :
    v ∉ sptree.domain s ∧ cwfs s → cwfs (sptree.insert v (infer_t.Infer_Tvar_db c) s) := by
  rintro ⟨_, hw⟩
  refine ⟨?_, Aux.M3PartA.wf_insert _ _ _ hw.2⟩
  change subst.wfs (fmsp.sp2fm (sptree.map _ _))
  rw [sp2fm_map, Aux.M3PartA.sp2fm_insert, Aux.M3PartA.of_update]
  apply Aux.M3PartA.wfs_update_sink
  · simpa [rmfmap.swfs,sp2fm_map] using hw.1
  · simp [encode_infer_t,term.vars,EMPTY]

/- HOL4: cwfs s ∧ tcwalk s t = Infer_Tuvar v ⇒
  v ∉ domain s ∧ ∃u. t = Infer_Tuvar u -/
theorem tcwalk_EQ_Infer_Tuvar (s : spt infer_t.infer_t) (t : infer_t.infer_t) (v : Nat) :
    cwfs s ∧ tcwalk s t = infer_t.Infer_Tuvar v → v ∉ sptree.domain s ∧ (∃ u, t = infer_t.Infer_Tuvar u) := by
  rintro ⟨hw, he⟩
  cases t with
  | Infer_Tvar_db => cases he
  | Infer_Tapp => cases he
  | Infer_Tuvar u =>
    refine ⟨?_, ⟨u,rfl⟩⟩
    have hf : subst.wfs (o_f encode_infer_t (fmsp.sp2fm s)) := by simpa [rmfmap.swfs, sp2fm_map] using hw.1
    have hv := cvwalk_rwt s u hw.2 hf
    rw [tcvwalk_correct s u hw, show tcvwalk s u = _ from he, encode_infer_t] at hv
    have hn := Aux.M3PartA.vwalk_var_free hf u v hv
    rw [substR_FDOM _ _ ⟨hf,hw.2,rfl⟩] at hn
    exact hn

/- HOL4: wf fm ∧ swfs (map encode_infer_t fm) ⇒ ∀x. ∃y. svwalk (map encode_infer_t fm) x = encode_infer_t y -/
theorem svwalk_result_encodable' (fm : spt infer_t.infer_t) :
    sptree.wf fm ∧ rmfmap.swfs (sptree.map encode_infer_t fm) →
      (∀ x, ∃ y, rmfmap.svwalk (sptree.map encode_infer_t fm) x = encode_infer_t y) := by
  intro h
  exact svwalk_result_encodable fm encode_infer_t ⟨h.1, h.2, fun n => ⟨.Infer_Tuvar n, rfl⟩⟩

/- HOL4: cwfs s ∧ tcvwalk s v = t ⇒
  t = Infer_Tuvar v ∧ v ∉ domain s ∨
  vars (encode_infer_t t) ⊆ substvars (encode_infer_t o_f sp2fm s) -/
theorem tcvwalk_substvars (s : spt infer_t.infer_t) (v : Nat) (t : infer_t.infer_t) :
    cwfs s ∧ tcvwalk s v = t →
      t = infer_t.Infer_Tuvar v ∧ v ∉ sptree.domain s ∨
        SUBSET (term.vars (encode_infer_t t)) (subst.substvars (o_f encode_infer_t (fmsp.sp2fm s))) := by
  rintro ⟨hw,rfl⟩
  let m := o_f encode_infer_t (fmsp.sp2fm s)
  have hf : subst.wfs m := by simpa [m,rmfmap.swfs,sp2fm_map] using hw.1
  have he := cvwalk_rwt s v hw.2 hf
  rw [tcvwalk_correct s v hw] at he
  rcases Aux.M3PartA.vwalk_range hf v with ⟨h,hn⟩ | hr
  · rw [show walk.vwalk m v = _ from he] at h
    exact Or.inl ⟨(encode_eq_var _ _).2.mp h, by rwa [substR_FDOM m s ⟨hf,hw.2,rfl⟩] at hn⟩
  · refine Or.inr (fun k hk => Or.inr ⟨_,⟨_,rfl,hr⟩,?_⟩)
    simpa only [show walk.vwalk m v = _ from he] using hk

/- HOL4: cwfs s ∧ tcwalk s t = u ⇒
  vars (encode_infer_t u) ⊆ rangevars (encode_infer_t o_f sp2fm s) ∪
                            vars (encode_infer_t t) -/
theorem tcwalk_rangevars (s : spt infer_t.infer_t) (t u : infer_t.infer_t) :
    cwfs s ∧ tcwalk s t = u →
      SUBSET (term.vars (encode_infer_t u))
        (UNION (subst.rangevars (o_f encode_infer_t (fmsp.sp2fm s))) (term.vars (encode_infer_t t))) := by
  rintro ⟨hw,rfl⟩
  cases t with
  | Infer_Tvar_db => exact fun _ h => Or.inr h
  | Infer_Tapp => exact fun _ h => Or.inr h
  | Infer_Tuvar v =>
    have hf : subst.wfs (o_f encode_infer_t (fmsp.sp2fm s)) := by simpa [rmfmap.swfs,sp2fm_map] using hw.1
    have he := cvwalk_rwt s v hw.2 hf
    rw [tcvwalk_correct s v hw] at he
    rcases Aux.M3PartA.vwalk_range hf v with ⟨h,_⟩ | hr
    · rw [he] at h
      intro k hk
      apply Or.inr
      change term.vars (encode_infer_t (tcvwalk s v)) k at hk
      rwa [h] at hk
    · rw [he] at hr
      exact fun k hk => Or.inl ⟨_,⟨_,rfl,hr⟩,hk⟩

/- HOL4: cwfs s ∧ v1 ≠ v2 ∧ v1 ∉ domain s ∧ v2 ∉ domain s ⇒
  cwfs (insert v1 (Infer_Tuvar v2) s) -/
theorem cwfs_var2_extend (s : spt infer_t.infer_t) (v1 v2 : Nat) :
    cwfs s ∧ v1 ≠ v2 ∧ v1 ∉ sptree.domain s ∧ v2 ∉ sptree.domain s →
      cwfs (sptree.insert v1 (infer_t.Infer_Tuvar v2) s) := by
  rintro ⟨hw, hne, _, h₂⟩
  refine ⟨?_, Aux.M3PartA.wf_insert _ _ _ hw.2⟩
  change subst.wfs (fmsp.sp2fm (sptree.map _ _))
  rw [sp2fm_map, Aux.M3PartA.sp2fm_insert, Aux.M3PartA.of_update]
  have hf : subst.wfs (o_f encode_infer_t (fmsp.sp2fm s)) := by simpa [rmfmap.swfs,sp2fm_map] using hw.1
  apply Aux.M3PartA.wfs_update_sink hf
  intro k (h : k = v2)
  subst k
  exact ⟨Ne.symm hne, by rwa [substR_FDOM _ s ⟨hf,hw.2,rfl⟩]⟩

/- HOL4: vars (encode_infer_ts is) = isvars is -/
theorem vars_encode_infer_ts («is» : List infer_t.infer_t) :
    term.vars (encode_infer_ts «is») = isvars «is» := by
  induction «is» <;> simp_all [encode_infer_ts, term.vars, isvars]

/- HOL4: PFLAT (([], l2) :: rest) =
  BAG_UNION (BAG_OF_LIST (MAP encode_infer_t l2)) (PFLAT rest) -/
theorem PFLAT_NIL1 (l2 : List infer_t.infer_t) (rest : List (List infer_t.infer_t × List infer_t.infer_t)) :
    PFLAT (([], l2) :: rest) = BAG_UNION (BAG_OF_LIST (MAP encode_infer_t l2)) (PFLAT rest) := by
  rfl

/- HOL4: ∀l1 l2.
    PFLAT ((l1,l2)::rest) =
    BAG_UNION (BAG_OF_LIST (MAP encode_infer_t l1))
              (BAG_UNION (BAG_OF_LIST (MAP encode_infer_t l2)) (PFLAT rest)) -/
theorem PFLAT_eqn (rest : List (List infer_t.infer_t × List infer_t.infer_t)) :
    ∀ l1 l2,
      PFLAT ((l1, l2) :: rest) =
        BAG_UNION (BAG_OF_LIST (MAP encode_infer_t l1))
          (BAG_UNION (BAG_OF_LIST (MAP encode_infer_t l2)) (PFLAT rest)) := by
  intro a b
  change BAG_UNION (BAG_OF_LIST ((a ++ b).map encode_infer_t)) (PFLAT rest) = _
  simp only [List.map_append, BAG_OF_LIST, List.foldr_append, MAP]
  rw [Aux.M3PartA.bag_fold]
  funext x
  simp [BAG_UNION, BAG_OF_LIST, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/- HOL4: wfs s ⇒
  vars (s ◁ encode_infer_ts L) =
  BIGUNION { vars (s ◁ encode_infer_t e) | MEM e L } -/
theorem vars_walkstar_encode_infer_ts (s : subst.subst atom) (L : List infer_t.infer_t) :
    subst.wfs s →
      term.vars (walkstar.walkstar s (encode_infer_ts L)) =
        BIGUNION (fun elt => ∃ e, elt = term.vars (walkstar.walkstar s (encode_infer_t e)) ∧ MEM e L) := by
  intro hw
  funext x
  have aux (l : List infer_t.infer_t) : term.vars (walkstar.walkstar s (encode_infer_ts l)) x ↔
      ∃ t ∈ l, term.vars (walkstar.walkstar s (encode_infer_t t)) x := by
    induction l with
    | nil => simp [encode_infer_ts, Aux.M3PartA.walkstar_const hw, term.vars, EMPTY]
    | cons a l ih => simp [encode_infer_ts, Aux.M3PartA.walkstar_pair hw, term.vars, UNION, ih]
  apply propext
  rw [aux]
  exact ⟨fun ⟨t,hm,ht⟩ => ⟨_,⟨t,rfl,hm⟩,ht⟩, fun ⟨_,⟨t,rfl,hm⟩,ht⟩ => ⟨t,hm,ht⟩⟩

/- HOL4: ∀x. (λ(s,k). cwfs s) x ∧ cunify_code x = INL y ⇒ kcunifywlR y x -/
theorem kcunifywl_ensures_decrease (y : spt infer_t.infer_t × kcunifkont) :
    ∀ x,
      (fun
              | ⟨s, k⟩ => cwfs s)
            x ∧
          cunify_code x = Sum.inl y →
        kcunifywlR y x := by
  rintro ⟨s,work⟩ ⟨hw,he⟩
  change cwfs s at hw
  let m := o_f encode_infer_t (fmsp.sp2fm s)
  have hf : subst.wfs m := by simpa [m,rmfmap.swfs,sp2fm_map] using hw.1
  have refl : SUBMAP (fmsp.sp2fm s) (fmsp.sp2fm s) := fun _ h => ⟨h,rfl⟩
  cases work with
  | nil => cases he
  | cons p rest =>
    rcases p with ⟨l,r⟩
    cases l <;> cases r
    case nil.nil =>
      cases he
      refine ⟨hw,hw,refl,?_,Or.inr ⟨?_,Nat.lt_succ_self _⟩⟩
      · exact fun _ h => h.elim Or.inl (fun h => Or.inr (Or.inr h))
      · exact funext fun _ => (Nat.zero_add _).symm
    case nil.cons => cases he
    case cons.nil => cases he
    case cons.cons a ts b us =>
      let tail := (ts,us) :: rest
      let work := (a::ts,b::us) :: rest
      let V := UNION (subst.substvars m) (cplist_vars work)
      have tail_v (x) (h : cplist_vars tail x) : V x := by
        rcases h with (h | h) | h
        · exact Or.inr (Or.inl (Or.inl (Or.inr h)))
        · exact Or.inr (Or.inl (Or.inr (Or.inr h)))
        · exact Or.inr (Or.inr h)
      have a_v {x} (h : term.vars (encode_infer_t a) x) : V x := Or.inr (Or.inl (Or.inl (Or.inl h)))
      have b_v {x} (h : term.vars (encode_infer_t b) x) : V x := Or.inr (Or.inl (Or.inr (Or.inl h)))
      have bag_eq : PFLAT work = BAG_INSERT (encode_infer_t a) (BAG_INSERT (encode_infer_t b) (PFLAT tail)) := by
        change PFLAT ((a::ts,b::us)::rest) = _
        rw [PFLAT_CONS2]
        rw [PFLAT_eqn]
        simp only [MAP,List.map_cons,BAG_OF_LIST,List.foldr_cons]
        rw [Aux.M3PartA.bag_insert_add,Aux.M3PartA.bag_insert_comm]
        rw [show PFLAT tail = _ from PFLAT_eqn rest ts us]
      have done_step (z) (h : cunify s a b = some z) : kcunifywlR (z,tail) (s,work) := by
        have rel := substR_unify m s ⟨hf,hw.2,rfl⟩ _ a rfl _ b rfl
        rw [h] at rel
        cases e : unifDef.unify m (encode_infer_t a) (encode_infer_t b) with
        | none => simp [e,OPTREL] at rel
        | some n =>
          simp only [e,OPTREL] at rel
          obtain ⟨_,_,rfl⟩ := rel
          obtain ⟨hz,hsub,_⟩ := cunify_unifier _ _ _ _ ⟨hw,h⟩
          refine ⟨hz,hw,?_,?_,Or.inl ?_⟩
          · apply (Aux.SUBMAP_iff _ _).2
            simpa only [Aux.M3PartA.sp2fm_look] using Aux.M3PartA.lookup_subspt s z hsub
          · rintro x (hx | hx)
            · rcases (Aux.M3PartA.unify_properties _ _ _ _ hf e).2.2 x hx with (hx | hx) | hx
              · exact a_v hx
              · exact b_v hx
              · exact Or.inl hx
            · exact tail_v x hx
          · rw [bag_eq]; exact mlt_BAG_INSERT2 _ _ _ _ (FINITE_BAG_PFLAT _)
      have app_step (l r c) (ha : tcwalk s a = .Infer_Tapp l c) (hb : tcwalk s b = .Infer_Tapp r c) :
          kcunifywlR (s,(l,r)::tail) (s,work) := by
        refine ⟨hw,hw,refl,?_,Or.inl ?_⟩
        · rintro x (hx | (hx | hx) | hx)
          · exact Or.inl hx
          · have v := tcwalk_rangevars _ _ _ ⟨hw,ha⟩ x
              (Or.inr (Or.inr (by rwa [vars_encode_infer_ts])))
            exact v.elim (fun h => Or.inl (Or.inr h)) a_v
          · have v := tcwalk_rangevars _ _ _ ⟨hw,hb⟩ x
              (Or.inr (Or.inr (by rwa [vars_encode_infer_ts])))
            exact v.elim (fun h => Or.inl (Or.inr h)) b_v
          · exact tail_v x hx
        · rw [bag_eq,PFLAT_eqn]
          let R := walkstar.walkstarR (β := atom) (fmsp.sp2fm (sptree.map encode_infer_t s))
          let B := PFLAT tail
          let L := BAG_OF_LIST (l.map encode_infer_t)
          let T := BAG_OF_LIST (r.map encode_infer_t)
          have hB := FINITE_BAG_PFLAT tail
          have step₁ : mlt1 R (BAG_UNION L (BAG_UNION T B)) (BAG_INSERT (encode_infer_t a) (BAG_UNION T B)) := by
            apply Aux.M3PartA.replace_bag _ _ (Aux.M3PartA.finite_bag_add_list _ _ hB)
            rintro x hx; obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx; exact walkstar_opth _ _ _ _ _ ⟨hw,ha,ht⟩
          have step₂ : mlt1 R (BAG_INSERT (encode_infer_t a) (BAG_UNION T B))
              (BAG_INSERT (encode_infer_t a) (BAG_INSERT (encode_infer_t b) B)) := by
            rw [← Aux.M3PartA.bag_add_insert,Aux.M3PartA.bag_insert_comm]
            apply Aux.M3PartA.replace_bag _ _ (Aux.M3PartA.finite_bag_insert hB _)
            rintro x hx; obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx; exact walkstar_opth _ _ _ _ _ ⟨hw,hb,ht⟩
          exact TC.step _ _ _ (.base _ _ step₁) (.base _ _ step₂)
      have eqn := cunify_thm s a b hw
      rw [tcwalk_correct _ _ hw,tcwalk_correct _ _ hw] at eqn
      have oc (l v) : EXISTS (fun i => coc s i v) l ↔ tcocwl s v [l] :=
        (cocl_EXISTS s l v).symm.trans (tcocwl_correct s l v hw)
      cases ha : tcwalk s a <;> cases hb : tcwalk s b <;>
        simp only [cunify_code,ha,hb] at he <;> simp only [ha,hb,oc] at eqn
      all_goals try split at he
      all_goals first | contradiction | (
        cases he
        first | apply done_step; simp_all only [if_true,if_false]
              | subst_vars; exact app_step _ _ _ ha hb)

/- HOL4: ∀x y. (λ(s,k). cwfs s) x ∧ cunify_code x = INL y ⇒ (λ(s,k). cwfs s) y -/
theorem kcunifywl_preserves_precond :
    ∀ x y,
      (fun
              | ⟨s, k⟩ => cwfs s)
            x ∧
          cunify_code x = Sum.inl y →
        (fun
            | ⟨s, k⟩ => cwfs s)
          y := by
  rintro ⟨s, k⟩ ⟨s', k'⟩ h
  exact (kcunifywl_ensures_decrease (s', k') (s, k) h).1

/- HOL4: ∀x. (λ(s,wl). cwfs s) x ⇒
      (λ(s,wl). kcunifywl s wl) x = TAILREC cunify_code x -/
theorem kcunifywl_cleaned :
    ∀ x,
      (fun
            | ⟨s, wl⟩ => cwfs s)
          x →
        (fun
              | ⟨s, wl⟩ => kcunifywl s wl)
            x =
          TAILREC cunify_code x := by
  exact Aux.M3PartA.tailrec_correct (fun _ _ => WF_kcunifywlR) kcunifywl_preserves_precond (fun x y => kcunifywl_ensures_decrease y x) kcunifywl_tcallish

/- HOL4: ∀s wl.
    tcunify s wl =
    case wl of
      [] => SOME s
    | ([],[])::v2 => tcunify s v2
    | ([],h::t)::v2 => NONE
    | (h::t,[])::v2 => NONE
    | (h::t,h'::t')::v2 =>
      case tcwalk s h of
        Infer_Tvar_db c =>
          (case tcwalk s h' of
             Infer_Tvar_db c' => if c = c' then tcunify s ((t,t')::v2) else NONE
           | Infer_Tapp l n => NONE
           | Infer_Tuvar v => tcunify (insert v (Infer_Tvar_db c) s) ((t,t')::v2))
      | Infer_Tapp l n =>
        (case tcwalk s h' of
           Infer_Tvar_db c => NONE
         | Infer_Tapp l' n' => if n = n' then tcunify s ((l,l')::(t,t')::v2) else NONE
         | Infer_Tuvar v => if tcocwl s v [l] then NONE else tcunify (insert v (Infer_Tapp l n) s) ((t,t')::v2))
      | Infer_Tuvar v =>
        case tcwalk s h' of
          Infer_Tvar_db c => tcunify (insert v (Infer_Tvar_db c) s) ((t,t')::v2)
        | Infer_Tapp l n => if tcocwl s v [l] then NONE else tcunify (insert v (Infer_Tapp l n) s) ((t,t')::v2)
        | Infer_Tuvar v' =>
          if v = v' then tcunify s ((t,t')::v2) else tcunify (insert v (Infer_Tuvar v') s) ((t,t')::v2) -/
theorem tcunify_thm :
    ∀ s wl,
      tcunify s wl =
        (match wl with
        | [] => some s
        | ([], []) :: v2 => tcunify s v2
        | ([], h :: t) :: v2 => none
        | (h :: t, []) :: v2 => none
        | (h :: t, h' :: t') :: v2 =>
          (match tcwalk s h with
          | infer_t.Infer_Tvar_db c =>
            (match tcwalk s h' with
            | infer_t.Infer_Tvar_db c' => (if c = c' then tcunify s ((t, t') :: v2) else none)
            | infer_t.Infer_Tapp l n => none
            | infer_t.Infer_Tuvar v => tcunify (sptree.insert v (infer_t.Infer_Tvar_db c) s) ((t, t') :: v2))
          | infer_t.Infer_Tapp l n =>
            (match tcwalk s h' with
            | infer_t.Infer_Tvar_db c => none
            | infer_t.Infer_Tapp l' n' => (if n = n' then tcunify s ((l, l') :: (t, t') :: v2) else none)
            | infer_t.Infer_Tuvar v =>
              (if tcocwl s v [l] then none
              else tcunify (sptree.insert v (infer_t.Infer_Tapp l n) s) ((t, t') :: v2)))
          | infer_t.Infer_Tuvar v =>
            (match tcwalk s h' with
            | infer_t.Infer_Tvar_db c => tcunify (sptree.insert v (infer_t.Infer_Tvar_db c) s) ((t, t') :: v2)
            | infer_t.Infer_Tapp l n =>
              (if tcocwl s v [l] then none
              else tcunify (sptree.insert v (infer_t.Infer_Tapp l n) s) ((t, t') :: v2))
            | infer_t.Infer_Tuvar v' =>
              (if v = v' then tcunify s ((t, t') :: v2)
              else tcunify (sptree.insert v (infer_t.Infer_Tuvar v') s) ((t, t') :: v2))))) := by
  intro s wl
  rw [show tcunify s wl = TAILCALL cunify_code (TAILREC cunify_code) (s,wl) from (TAILREC_pick _).property _]
  cases wl with
  | nil => rfl
  | cons p wl =>
    rcases p with ⟨a,b⟩
    cases a with
    | nil => cases b <;> rfl
    | cons a l =>
      cases b with
      | nil => rfl
      | cons b m =>
        simp only [TAILCALL, cunify_code]
        cases tcwalk s a <;> cases tcwalk s b <;> simp [tcunify] <;> split <;> rfl

/- HOL4: ∀p_1 p_2. cwfs p_1 ⇒ kcunifywl p_1 p_2 = tcunify p_1 p_2 -/
theorem tcunify_correct0 :
    ∀ p_1 p_2, cwfs p_1 → kcunifywl p_1 p_2 = tcunify p_1 p_2 := by
  intro s k h
  exact kcunifywl_cleaned (s, k) h

/- HOL4: cwfs s ⇒ cunify s t1 t2 = tcunify s [([t1],[t2])] -/
theorem tcunify_correct (s : spt infer_t.infer_t) (t1 t2 : infer_t.infer_t) :
    cwfs s → cunify s t1 t2 = tcunify s [([t1], [t2])] := by
  intro hw
  rw [← tcunify_correct0 _ _ hw]
  change _ = apply_cunifk [] (cunifyl s [t1] [t2])
  rw [cunifyl_CONS2 _ _ _ _ _ hw]
  cases h : cunify s t1 t2 with
  | none => rfl
  | some m =>
    have := cunify_preserves_cwfs _ _ _ _ ⟨hw,h⟩
    exact (cunifyl_NIL2 m this).symm

/- HOL4: (!t. (?t'. t = encode_infer_t t') ⇒ (encode_infer_t (decode_infer_t t) = t)) ∧
  (!ts. (?ts'. ts = encode_infer_ts ts') ⇒ (encode_infer_ts (decode_infer_ts ts) = ts)) -/
end unify

namespace Aux.M3PartA
open HOL unify

theorem tree_wfs {m : fmap Nat infer_t.infer_t} (h : t_wfs m) : cwfs (fmsp.fm2sp m) :=
  ⟨by simpa [rmfmap.swfs, sp2fm_map, sp2fm_fm2sp] using h, (fm2sp_spec m).1⟩

theorem finite_wfs {s : spt infer_t.infer_t} (h : cwfs s) : t_wfs (fmsp.sp2fm s) := by
  simpa [rmfmap.swfs, sp2fm_map] using h.1

theorem unify_tree (s : spt infer_t.infer_t) (a b : infer_t.infer_t) :
    t_unify (fmsp.sp2fm s) a b = (cunify s a b).map fmsp.sp2fm := by
  simp only [cunify, t_unify, rmfmap.sunify, sp2fm_map, Option.map_map]
  cases unifDef.unify _ _ _ <;> simp [Function.comp_def, sp2fm_map, sp2fm_fm2sp]

theorem unify_list_tree (s : spt infer_t.infer_t) (a b : List infer_t.infer_t) (hw : cwfs s) :
    ts_unify (fmsp.sp2fm s) a b = (cunifyl s a b).map fmsp.sp2fm := by
  induction a generalizing b s with
  | nil => cases b <;> simp [ts_unify,cunifyl_NIL2 _ hw,cunifyl_NILCONS _ _ _ hw]
  | cons a l ih =>
    cases b with
    | nil => simp [ts_unify,cunifyl_CONSNIL _ _ _ hw]
    | cons b r =>
      rw [ts_unify, unify_tree, cunifyl_CONS2 _ _ _ _ _ hw]
      cases h : cunify s a b with
      | none => rfl
      | some m => exact ih m r (cunify_preserves_cwfs s a b m ⟨hw,h⟩)

theorem walk_tree (s : spt infer_t.infer_t) (a : infer_t.infer_t) :
    t_walk (fmsp.sp2fm s) a = cwalk s a := by
  simp [t_walk,cwalk,rmfmap.swalk,sp2fm_map]

theorem oc_tree (s : spt infer_t.infer_t) (a : infer_t.infer_t) (v) :
    t_oc (fmsp.sp2fm s) a v ↔ coc s a v := by
  simp [t_oc,coc,rmfmap.soc,sp2fm_map]

end Aux.M3PartA

namespace unify
open HOL

theorem decode_right_inverse_2028 :
    (∀ t, (∃ t', t = encode_infer_t t') → encode_infer_t (decode_infer_t t) = t) ∧
      (∀ ts, (∃ ts', ts = encode_infer_ts ts') → encode_infer_ts (decode_infer_ts ts) = ts) := by
  exact decode_right_inverse

/- HOL4: !s'. t_wfs s' ⇒
   ∀P.
     (∀v. (∀v1 u. (FLOOKUP s' v = SOME v1) ∧ (v1 = Infer_Tuvar u) ⇒ P u) ⇒ P v) ⇒
     ∀v. P v -/
theorem t_vwalk_ind' :
    ∀ s',
      t_wfs s' →
        (∀ (P : Nat → Prop),
          (∀ v, (∀ v1 u, FLOOKUP s' v = some v1 ∧ v1 = infer_t.Infer_Tuvar u → P u) → P v) → (∀ v, P v)) := by
  intro s hw P step
  apply Aux.M3PartA.wf_ind (R := t_vR s) hw
  intro v ih
  apply step
  rintro _ u ⟨h, rfl⟩
  apply ih u
  change s.look v = _ at h
  simp [t_vR, subst.vR, FLOOKUP, o_f, h, encode_infer_t, term.vars]

/- HOL4: t_wfs s ⇒
  (∀P. (∀v. (∀v1 u. FLOOKUP s v = SOME v1 ∧ v1 = Infer_Tuvar u ⇒ P u) ⇒ P v) ⇒ ∀v. P v) -/
theorem t_vwalk_ind (s : fmap Nat infer_t.infer_t) :
    t_wfs s →
      (∀ (P : Nat → Prop),
        (∀ v, (∀ v1 u, FLOOKUP s v = some v1 ∧ v1 = infer_t.Infer_Tuvar u → P u) → P v) → (∀ v, P v)) := by
  exact t_vwalk_ind' s

/- HOL4: !s.
  t_wfs s ⇒
  (!v.
    t_vwalk s v =
    case FLOOKUP s v of
      | NONE => Infer_Tuvar v
      | SOME (Infer_Tuvar u) => t_vwalk s u
      | SOME (Infer_Tapp ts tc) => Infer_Tapp ts tc
      | SOME (Infer_Tvar_db n) => Infer_Tvar_db n) -/
theorem t_vwalk_eqn :
    ∀ s,
      t_wfs s →
        (∀ v,
          t_vwalk s v =
            (match FLOOKUP s v with
            | none => infer_t.Infer_Tuvar v
            | some (infer_t.Infer_Tvar_db n) => infer_t.Infer_Tvar_db n
            | some (infer_t.Infer_Tapp ts tc) => infer_t.Infer_Tapp ts tc
            | some (infer_t.Infer_Tuvar u) => t_vwalk s u)) := by
  intro s hw v
  unfold t_vwalk
  rw [Aux.M3PartA.vwalk_eq hw]
  cases h : s.look v with
  | none => simp [FLOOKUP, o_f, h, decode_infer_t]
  | some t =>
    cases t <;> simp [FLOOKUP, o_f, h, encode_infer_t, decode_infer_t, decode_left_inverse.2]

/- HOL4: (!s v. t_walk s (Infer_Tuvar v) = t_vwalk s v) ∧
 (!s ts tc. t_walk s (Infer_Tapp ts tc) = Infer_Tapp ts tc) ∧
 (!s n. t_walk s (Infer_Tvar_db n) = Infer_Tvar_db n) -/
theorem t_walk_eqn :
    (∀ s v, t_walk s (infer_t.Infer_Tuvar v) = t_vwalk s v) ∧
      (∀ s ts tc, t_walk s (infer_t.Infer_Tapp ts tc) = infer_t.Infer_Tapp ts tc) ∧
        (∀ s n, t_walk s (infer_t.Infer_Tvar_db n) = infer_t.Infer_Tvar_db n) := by
  refine ⟨fun _ _ => rfl, ?_, fun _ _ => rfl⟩
  intro s ts tc
  simp [t_walk, encode_infer_t, walk.walk, decode_infer_t, decode_left_inverse.2]

/- HOL4: !s. t_wfs s ⇒ !u. vwalk (encode_infer_t o_f s) u = encode_infer_t (t_vwalk s u) -/
theorem encode_vwalk :
    ∀ s, t_wfs s → (∀ u, walk.vwalk (o_f encode_infer_t s) u = encode_infer_t (t_vwalk s u)) := by
  intro s hw v
  let t := fmsp.fm2sp s
  have he : fmsp.sp2fm t = s := Aux.M3PartA.sp2fm_fm2sp _
  have h := cvwalk_rwt t v (Aux.M3PartA.fm2sp_spec s).1 (by rwa [he])
  rw [he] at h
  rw [h]
  unfold t_vwalk
  rw [h, decode_left_inverse.1]

/- HOL4: !l v s.
  oc (encode_infer_t o_f s) (encode_infer_ts l) v ⇔
  EXISTS (λt. oc (encode_infer_t o_f s) (encode_infer_t t) v) l -/
theorem t_oc_eqn_help :
    ∀ l v s,
      walkstar.oc (o_f encode_infer_t s) (encode_infer_ts l) v ↔
        EXISTS (fun t => walkstar.oc (o_f encode_infer_t s) (encode_infer_t t) v) l := by
  intro l v s
  induction l <;> simp_all [encode_infer_ts, EXISTS, Aux.M3PartA.oc_pair, Aux.M3PartA.oc_const]

/- HOL4: !s. t_wfs s ⇒
  !t v. t_oc s t v =
    case t_walk s t of
      | Infer_Tuvar u => v = u
      | Infer_Tapp ts tc => EXISTS (\t. t_oc s t v) ts
      | Infer_Tvar_db n => F -/
theorem t_oc_eqn :
    ∀ s,
      t_wfs s →
        (∀ t v,
          t_oc s t v ↔
            (match t_walk s t with
            | infer_t.Infer_Tvar_db n => False
            | infer_t.Infer_Tapp ts tc => EXISTS (fun t => t_oc s t v) ts
            | infer_t.Infer_Tuvar u => v = u)) := by
  intro s hw t v
  change walkstar.oc _ _ _ ↔ _
  have ew : walk.walk (o_f encode_infer_t s) (encode_infer_t t) = encode_infer_t (t_walk s t) := by
    cases t <;> simp [walk.walk, encode_infer_t, t_walk_eqn.1, t_walk_eqn.2.1, t_walk_eqn.2.2, encode_vwalk s hw]
  rw [Aux.M3PartA.oc_walk hw, ew]
  cases he : t_walk s t with
  | Infer_Tvar_db n => simp [encode_infer_t, Aux.M3PartA.oc_const]
  | Infer_Tapp l tc => simp [encode_infer_t, Aux.M3PartA.oc_const, Aux.M3PartA.oc_pair, t_oc_eqn_help, t_oc]
  | Infer_Tuvar u =>
    have hfree : u ∉ FDOM s := by
      cases t <;> simp [t_walk_eqn.1, t_walk_eqn.2.1, t_walk_eqn.2.2] at he
      rename_i z
      have hv := encode_vwalk s hw z
      rw [he, encode_infer_t] at hv
      simpa only [Aux.M3PartA.fdom_map] using Aux.M3PartA.vwalk_var_free hw z u hv
    rw [encode_infer_t]
    exact Aux.M3PartA.oc_free_var hw (by rwa [Aux.M3PartA.fdom_map])

/- HOL4: !s v t.
  t_ext_s_check s v t = if t_oc s t v then NONE else SOME (s |+ (v,t)) -/
theorem t_ext_s_check_eqn :
    ∀ s v t, t_ext_s_check s v t = (if t_oc s t v then none else some (FUPDATE s (v, t))) := by
  intro s v t
  unfold t_ext_s_check unifDef.ext_s_check t_oc
  split <;> simp
  apply Aux.fmap_ext
  intro x
  cases he : s.look x <;> by_cases h : x = v <;> simp [o_f, FUPDATE, h, decode_left_inverse.1, he]

/- HOL4: ∀s. t_wfs s ⇒
      ∀t. walk (encode_infer_t o_f s) (encode_infer_t t) = encode_infer_t (t_walk s t) -/
theorem encode_walk :
    ∀ s, t_wfs s → (∀ t, walk.walk (o_f encode_infer_t s) (encode_infer_t t) = encode_infer_t (t_walk s t)) := by
  intro s h t
  cases t <;> simp [t_walk_eqn.1, t_walk_eqn.2.1, t_walk_eqn.2.2, encode_infer_t, walk.walk, encode_vwalk s h]

/- HOL4: (∀t t1 t2.
    (encode_infer_t t = Pair t1 t2) ⇒
      ((t1 = Const Tapp_tag) ∧
       (∃tc ts. t2 = Pair (Const (TC_tag tc)) (encode_infer_ts ts)))) -/
theorem encode_pair_cases :
    ∀ t t1 t2,
      encode_infer_t t = term.Pair t1 t2 →
        t1 = term.Const Tapp_tag ∧ (∃ tc ts, t2 = term.Pair (term.Const (TC_tag tc)) (encode_infer_ts ts)) := by
  intro t t1 t2
  cases t <;> simp [encode_infer_t] <;> grind

/- HOL4: !s t1 t2 s' t1' t2'.
  (s = (encode_infer_t o_f s')) ∧
  (((t1 = encode_infer_t t1') ∧ (t2 = encode_infer_t t2')) ∨
   (∃c. (t1 = Const c) ∧ (t2 = Const c) ∧ (t1' = t2')) ∨
   (∃c ts1 ts2.
     (t1 = Pair (Const c) (encode_infer_ts ts1)) ∧
     (t2 = Pair (Const c) (encode_infer_ts ts2)) ∧
     (t1' = Infer_Tapp ts1 ARB) ∧
     (t2' = Infer_Tapp ts2 ARB)) ∨
   (∃ts1 ts2.
      (t1 = encode_infer_ts ts1) ∧
      (t2 = encode_infer_ts ts2) ∧
      (t1' = Infer_Tapp ts1 ARB) ∧
      (t2' = Infer_Tapp ts2 ARB))) ∧
  t_wfs s' ⇒
  (unify s t1 t2
   =
   OPTION_MAP ((o_f) encode_infer_t) (t_unify s' t1' t2')) -/
theorem encode_unify_lemma :
    ∀ s t1 t2 s' t1' t2',
      s = o_f encode_infer_t s' ∧
          (t1 = encode_infer_t t1' ∧ t2 = encode_infer_t t2' ∨
              (∃ c, t1 = term.Const c ∧ t2 = term.Const c ∧ t1' = t2') ∨
                (∃ c ts1 ts2,
                    t1 = term.Pair (term.Const c) (encode_infer_ts ts1) ∧
                      t2 = term.Pair (term.Const c) (encode_infer_ts ts2) ∧
                        t1' = infer_t.Infer_Tapp ts1 ARB ∧ t2' = infer_t.Infer_Tapp ts2 ARB) ∨
                  (∃ ts1 ts2,
                    t1 = encode_infer_ts ts1 ∧
                      t2 = encode_infer_ts ts2 ∧
                        t1' = infer_t.Infer_Tapp ts1 ARB ∧ t2' = infer_t.Infer_Tapp ts2 ARB)) ∧
            t_wfs s' →
        unifDef.unify s t1 t2 = OPTION_MAP (HOL.o_f encode_infer_t) (t_unify s' t1' t2') := by
  rintro _ _ _ m x y ⟨rfl,h,hw⟩
  let sp := fmsp.fm2sp m
  have hm : fmsp.sp2fm sp = m := Aux.M3PartA.sp2fm_fm2sp _
  have hs : substR (o_f encode_infer_t m) sp := ⟨hw,(Aux.M3PartA.fm2sp_spec _).1, by rw [hm]⟩
  have base (a b) :
      unifDef.unify (o_f encode_infer_t m) (encode_infer_t a) (encode_infer_t b) =
        OPTION_MAP (o_f encode_infer_t) (t_unify m a b) := by
    have rel := substR_unify _ _ hs _ a rfl _ b rfl
    rw [← hm,Aux.M3PartA.unify_tree,hm]
    cases h1 : unifDef.unify _ _ _ <;> cases h2 : cunify sp a b <;>
      simp_all [OPTION_MAP,OPTREL,substR]
  rcases h with ⟨rfl,rfl⟩ | ⟨c,rfl,rfl,rfl⟩ | ⟨c,l,r,rfl,rfl,rfl,rfl⟩ | ⟨l,r,rfl,rfl,rfl,rfl⟩
  · exact base _ _
  · rw [← base,Aux.M3PartA.unify_same hw,Aux.M3PartA.unify_same hw]
  all_goals rw [← base]
  all_goals simp [encode_infer_t,Aux.M3PartA.tagged_pair hw]

/- HOL4: !s t1 t2 s' t1' t2'.
  (s = encode_infer_t o_f s') ∧
  (t1 = encode_infer_t t1') ∧ (t2 = encode_infer_t t2') ∧
  t_wfs s' ⇒
  (unify s t1 t2
   =
   OPTION_MAP ((o_f) encode_infer_t) (t_unify s' t1' t2')) -/
theorem encode_unify :
    ∀ s t1 t2 s' t1' t2',
      s = o_f encode_infer_t s' ∧ t1 = encode_infer_t t1' ∧ t2 = encode_infer_t t2' ∧ t_wfs s' →
        unifDef.unify s t1 t2 = OPTION_MAP (HOL.o_f encode_infer_t) (t_unify s' t1' t2') := by
  rintro s t1 t2 s' a b ⟨h, ha, hb, hw⟩
  exact encode_unify_lemma _ _ _ _ _ _ ⟨h, Or.inl ⟨ha, hb⟩, hw⟩

/- HOL4: !s t1 t2 s'. wfs s ∧ (unify s t1 t2 = SOME s') ⇒ wfs s' -/
theorem wfs_unify {α : Type} :
    ∀ (s : subst.subst α) t1 t2 s', subst.wfs s ∧ unifDef.unify s t1 t2 = some s' → subst.wfs s' := by
  rintro s a b sx ⟨hw,he⟩
  let sp := fmsp.fm2sp s
  have hf : fmsp.sp2fm sp = s := Aux.M3PartA.sp2fm_fm2sp _
  have h : rmfmap.sunify sp a b = some (fmsp.fm2sp sx) := by simp [rmfmap.sunify,hf,he]
  have hs := sunify_preserves_swfs _ _ _ _ ⟨by simpa [rmfmap.swfs,hf] using hw,h⟩
  simpa [rmfmap.swfs,Aux.M3PartA.sp2fm_fm2sp] using hs

/- HOL4: !s l1 l2.
    t_wfs s ⇒
    (ts_unify s l1 l2 =
     OPTION_MAP
     ((o_f) decode_infer_t)
     (unify (encode_infer_t o_f s) (encode_infer_ts l1) (encode_infer_ts l2))) -/
theorem ts_unify_thm :
    ∀ s l1 l2,
      t_wfs s →
        ts_unify s l1 l2 =
          OPTION_MAP (HOL.o_f decode_infer_t)
            (unifDef.unify (o_f encode_infer_t s) (encode_infer_ts l1) (encode_infer_ts l2)) := by
  intro m l r hw
  let s := fmsp.fm2sp m
  have he : fmsp.sp2fm s = m := Aux.M3PartA.sp2fm_fm2sp _
  rw [← he,Aux.M3PartA.unify_list_tree _ _ _ (Aux.M3PartA.tree_wfs hw)]
  simp only [cunifyl,rmfmap.sunify,sp2fm_map,Option.map_map]
  cases unifDef.unify _ _ _ <;> simp [OPTION_MAP,Function.comp_def,sp2fm_map,Aux.M3PartA.sp2fm_fm2sp]

/- HOL4: (!t1 t2 s.
  t_wfs s ⇒
  (t_unify s t1 t2 =
   case (t_walk s t1, t_walk s t2) of
      (Infer_Tuvar v1, Infer_Tuvar v2) =>
        SOME (if v1 = v2 then s else s |+ (v1,Infer_Tuvar v2))
    | (Infer_Tuvar v1, t2) => t_ext_s_check s v1 t2
    | (t1, Infer_Tuvar v2) => t_ext_s_check s v2 t1
    | (Infer_Tapp ts1 tc1, Infer_Tapp ts2 tc2) =>
        if tc1 = tc2 then
          ts_unify s ts1 ts2
        else
          NONE
    | (Infer_Tvar_db n1, Infer_Tvar_db n2) =>
        if n1 = n2 then
          SOME s
        else
          NONE
    | _ => NONE)) -/
theorem t_unify_eqn :
    ∀ t1 t2 s,
      t_wfs s →
        t_unify s t1 t2 =
          (match (t_walk s t1, t_walk s t2) with
          | (infer_t.Infer_Tvar_db n1, infer_t.Infer_Tvar_db n2) => (if n1 = n2 then some s else none)
          | (infer_t.Infer_Tvar_db n1, infer_t.Infer_Tapp v23 v24) => none
          | (infer_t.Infer_Tvar_db n1, infer_t.Infer_Tuvar v25) =>
            t_ext_s_check s v25 (infer_t.Infer_Tvar_db n1)
          | (infer_t.Infer_Tapp ts1 tc1, infer_t.Infer_Tvar_db v30) => none
          | (infer_t.Infer_Tapp ts1 tc1, infer_t.Infer_Tapp ts2 tc2) =>
            (if tc1 = tc2 then ts_unify s ts1 ts2 else none)
          | (infer_t.Infer_Tapp ts1 tc1, infer_t.Infer_Tuvar v33) =>
            t_ext_s_check s v33 (infer_t.Infer_Tapp ts1 tc1)
          | (infer_t.Infer_Tuvar v1, infer_t.Infer_Tvar_db v42) =>
            t_ext_s_check s v1 (infer_t.Infer_Tvar_db v42)
          | (infer_t.Infer_Tuvar v1, infer_t.Infer_Tapp v43 v44) =>
            t_ext_s_check s v1 (infer_t.Infer_Tapp v43 v44)
          | (infer_t.Infer_Tuvar v1, infer_t.Infer_Tuvar v2) =>
            some (if v1 = v2 then s else FUPDATE s (v1, infer_t.Infer_Tuvar v2))) := by
  intro a b m hw
  let sp := fmsp.fm2sp m
  have he : fmsp.sp2fm sp = m := Aux.M3PartA.sp2fm_fm2sp _
  have hs : cwfs sp := Aux.M3PartA.tree_wfs hw
  rw [← he, Aux.M3PartA.unify_tree, cunify_thm _ _ _ hs, Aux.M3PartA.walk_tree, Aux.M3PartA.walk_tree]
  cases ha : cwalk sp a <;> cases hb : cwalk sp b <;> simp only [Option.map_none,Option.map_some,Aux.M3PartA.sp2fm_insert]
  all_goals try rw [t_ext_s_check_eqn, Aux.M3PartA.oc_tree, coc_thm _ _ _ hs, cwalk_thm _ _ hs]
  all_goals repeat' split
  all_goals simp_all [Aux.M3PartA.unify_list_tree _ _ _ hs,Aux.M3PartA.sp2fm_insert]
  rw [← he,Aux.M3PartA.unify_list_tree _ _ _ hs]

/- HOL4: !P0 P1.
      (!s t1 t2.
         (!ts1 ts2 tc2.
            t_walk s t1 = Infer_Tapp ts1 tc2 /\
            t_walk s t2 = Infer_Tapp ts2 tc2 ==>
            P1 s ts1 ts2) ==>
         P0 s t1 t2) /\
      (!s ts1 ts2.
         (!t1 ts1' t2 ts2' s'.
            (ts1 = t1::ts1' /\ ts2 = t2::ts2') /\
            t_unify s t1 t2 = SOME s' ==>
            P1 s' ts1' ts2') /\
         (!t1 ts1' t2 ts2'.
            ts1 = t1::ts1' /\ ts2 = t2::ts2' ==> P0 s t1 t2) ==>
         P1 s ts1 ts2) ==>
      (!s t1 t2. t_wfs s ==> P0 s t1 t2) /\
      (!s ts1 ts2. t_wfs s ==> P1 s ts1 ts2) -/
theorem t_unify_ind :
    ∀ (P0 : fmap Nat infer_t.infer_t → infer_t.infer_t → infer_t.infer_t → Prop)
      (P1 : fmap Nat infer_t.infer_t → List infer_t.infer_t → List infer_t.infer_t → Prop),
      (∀ s t1 t2,
            (∀ ts1 ts2 tc2,
                t_walk s t1 = infer_t.Infer_Tapp ts1 tc2 ∧ t_walk s t2 = infer_t.Infer_Tapp ts2 tc2 →
                  P1 s ts1 ts2) →
              P0 s t1 t2) ∧
          (∀ s ts1 ts2,
            (∀ t1 ts1' t2 ts2' s',
                  (ts1 = t1 :: ts1' ∧ ts2 = t2 :: ts2') ∧ t_unify s t1 t2 = some s' → P1 s' ts1' ts2') ∧
                (∀ t1 ts1' t2 ts2', ts1 = t1 :: ts1' ∧ ts2 = t2 :: ts2' → P0 s t1 t2) →
              P1 s ts1 ts2) →
        (∀ s t1 t2, t_wfs s → P0 s t1 t2) ∧ (∀ s ts1 ts2, t_wfs s → P1 s ts1 ts2) := by
  rintro P Q ⟨pt,pl⟩
  let goal := fun (p : subst.subst atom × term.term atom × term.term atom) =>
    ∀ s, p.1 = o_f encode_infer_t s → t_wfs s →
      (∀ t u, p.2 = (encode_infer_t t,encode_infer_t u) → P s t u) ∧
      (∀ l r, p.2 = (encode_infer_ts l,encode_infer_ts r) → Q s l r)
  have H (p) : goal p := by
    apply Aux.M3PartA.wf_ind (Aux.M3PartA.hol_wf (Aux.M3PartA.wf_tc
      (Aux.M3PartA.wellFounded_of_WF Aux.M3PartA.unify_order_wf))) goal _ p
    rintro ⟨m,a,b⟩ ih s (rfl : m = o_f encode_infer_t s) hw
    let m := o_f encode_infer_t s
    have hf : subst.wfs m := hw
    have hs := (Aux.M3PartA.result_self hf a b).2.1
    constructor
    · rintro t u h
      cases h
      apply pt
      rintro l r k ⟨hl,hr⟩
      have h1 := encode_walk s hw t
      have h2 := encode_walk s hw u
      rw [hl,encode_infer_t] at h1
      rw [hr,encode_infer_t] at h2
      have step1 := (Aux.M3PartA.pair_order hf hf hs h1 h2 (fun _ h => Or.inr h)).2
      have step2 := (Aux.M3PartA.pair_order hf hf hs
        (t := term.Pair (term.Const (TC_tag k)) (encode_infer_ts l))
        (u := term.Pair (term.Const (TC_tag k)) (encode_infer_ts r)) rfl rfl (fun _ h => Or.inr h)).2
      exact (ih _ (.step _ _ _ (.base _ _ step2) (.base _ _ step1)) s rfl hw).2 l r rfl
    · rintro l r h
      cases h
      apply pl
      constructor
      · rintro t ts u us n ⟨⟨rfl,rfl⟩,hu⟩
        have he := encode_unify m _ _ s t u ⟨rfl,rfl,rfl,hw⟩
        rw [hu] at he
        obtain ⟨hn,hm,hv⟩ := Aux.M3PartA.unify_properties _ _ _ _ hf he
        have step1 := (Aux.M3PartA.pair_order hf hf hs
          (t := encode_infer_ts (t :: ts)) (u := encode_infer_ts (u :: us)) rfl rfl (fun _ h => Or.inr h)).1
        have step2 := (Aux.M3PartA.pair_order hf hn hm
          (t := encode_infer_ts (t :: ts)) (u := encode_infer_ts (u :: us)) rfl rfl
          (fun k hk => step1.2.2.1 k (hv k hk))).2
        exact (ih _ (.base _ _ step2) n rfl hn).2 _ _ rfl
      · rintro t ts u us ⟨rfl,rfl⟩
        have step1 := (Aux.M3PartA.pair_order hf hf hs
          (t := encode_infer_ts (t :: ts)) (u := encode_infer_ts (u :: us)) rfl rfl (fun _ h => Or.inr h)).1
        exact (ih _ (.base _ _ step1) s rfl hw).1 _ _ rfl
  exact ⟨fun s t u hw => (H (_,encode_infer_t t,encode_infer_t u) s rfl hw).1 _ _ rfl,
    fun s l r hw => (H (_,encode_infer_ts l,encode_infer_ts r) s rfl hw).2 _ _ rfl⟩

/- HOL4: (!s n.
  apply_subst_t s (Infer_Tuvar n) =
   case FLOOKUP s n of
     | NONE => Infer_Tuvar n
     | SOME t => t) ∧
 (!s ts tc.
  apply_subst_t s (Infer_Tapp ts tc) =
    Infer_Tapp (MAP (apply_subst_t s) ts) tc) ∧
 (!s n.
  apply_subst_t s (Infer_Tvar_db n) =
    Infer_Tvar_db n) -/
theorem apply_subst_t_eqn :
    (∀ s n,
        apply_subst_t s (infer_t.Infer_Tuvar n) =
          (match FLOOKUP s n with
          | none => infer_t.Infer_Tuvar n
          | some t => t)) ∧
      (∀ s ts tc,
          apply_subst_t s (infer_t.Infer_Tapp ts tc) = infer_t.Infer_Tapp (MAP (apply_subst_t s) ts) tc) ∧
        (∀ s n, apply_subst_t s (infer_t.Infer_Tvar_db n) = infer_t.Infer_Tvar_db n) := by
  refine ⟨?_, ?_, fun _ _ => rfl⟩
  · intro s n
    cases h : s.look n <;> simp [apply_subst_t, encode_infer_t, subst.subst_APPLY, FLOOKUP, o_f, h, decode_infer_t, decode_left_inverse.1]
  · intro s l tc
    have aux (ts : List infer_t.infer_t) : decode_infer_ts (subst.subst_APPLY (o_f encode_infer_t s) (encode_infer_ts ts)) = MAP (apply_subst_t s) ts := by
      induction ts <;> simp_all [encode_infer_ts, subst.subst_APPLY, decode_infer_ts, apply_subst_t, MAP]
    simp [apply_subst_t, encode_infer_t, subst.subst_APPLY, decode_infer_t, aux]

/- HOL4: t_walkstar s t = cwalkstar (fm2sp s) t -/
theorem t_walkstar_cwalkstar (s : fmap Nat infer_t.infer_t) (t : infer_t.infer_t) :
    t_walkstar s t = cwalkstar (fmsp.fm2sp s) t := by
  simp [t_walkstar, cwalkstar, Aux.M3PartA.sp2fm_fm2sp]

/- HOL4: !l s.
  t_wfs s ⇒
  (decode_infer_ts ((encode_infer_t o_f s) ◁ encode_infer_ts l) =
   MAP (t_walkstar s) l) -/
theorem ts_walkstar_thm :
    ∀ l s,
      t_wfs s →
        decode_infer_ts (walkstar.walkstar (o_f encode_infer_t s) (encode_infer_ts l)) = MAP (t_walkstar s) l := by
  intro l s h
  have E : cwalkstar (fmsp.fm2sp s) = t_walkstar s := funext fun t => (t_walkstar_cwalkstar s t).symm
  simpa only [E, Aux.M3PartA.sp2fm_fm2sp] using
    (decode_infer_ts_walkstar (fmsp.fm2sp s) l (by simpa [Aux.M3PartA.sp2fm_fm2sp] using h))

/- HOL4: !s. t_wfs s ⇒
  !t.
    t_walkstar s t =
    case t_walk s t of
      | Infer_Tuvar v => Infer_Tuvar v
      | Infer_Tapp ts tctor => Infer_Tapp (MAP (t_walkstar s) ts) tctor
      | Infer_Tvar_db n => Infer_Tvar_db n -/
theorem t_walkstar_eqn :
    ∀ s,
      t_wfs s →
        (∀ t,
          t_walkstar s t =
            (match t_walk s t with
            | infer_t.Infer_Tvar_db n => infer_t.Infer_Tvar_db n
            | infer_t.Infer_Tapp ts tctor => infer_t.Infer_Tapp (MAP (t_walkstar s) ts) tctor
            | infer_t.Infer_Tuvar v => infer_t.Infer_Tuvar v)) := by
  intro s hw t
  unfold t_walkstar
  rw [Aux.M3PartA.walkstar_eq hw, encode_walk s hw]
  cases t_walk s t <;> simp [encode_infer_t, Aux.M3PartA.walkstar_const hw, Aux.M3PartA.walkstar_pair hw, decode_infer_t, ts_walkstar_thm _ s hw] <;> intros <;> rfl

/- HOL4: !s. t_wfs s ==>
     !P.
       (!t.
          (!ts tt a. (t_walk s t = Infer_Tapp ts tt) /\ MEM a ts ==> P a) ==>
          P t) ==>
       !t. P t -/
theorem t_walkstar_ind :
    ∀ s,
      t_wfs s →
        (∀ (P : infer_t.infer_t → Prop),
          (∀ t, (∀ ts tt a, t_walk s t = infer_t.Infer_Tapp ts tt ∧ MEM a ts → P a) → P t) → (∀ t, P t)) := by
  intro s hw P step x
  apply (InvImage.wf encode_infer_t (Aux.M3PartA.wf_tc (Aux.M3PartA.walk_child_wf hw))).induction x
  intro t ih
  apply step
  rintro ts tc a ⟨he,ha⟩
  apply ih a
  have hw' := encode_walk s hw t
  rw [he, encode_infer_t] at hw'
  exact TC.step _ _ _ (Aux.M3PartA.list_child _ _ _ ha)
    (TC.step _ _ _ (.base _ _ ⟨_,_,rfl,Or.inr rfl⟩) (.base _ _ ⟨_,_,hw',Or.inr rfl⟩))

/- HOL4: !s. t_collapse s = FUN_FMAP (\v. t_walkstar s (Infer_Tuvar v)) (FDOM s) -/
theorem t_collapse_eqn :
    ∀ s, t_collapse s = FUN_FMAP (fun v => t_walkstar s (infer_t.Infer_Tuvar v)) (FDOM s) := by
  intro s
  unfold t_collapse collapse.collapse
  rw [Aux.M3PartA.fdom_map]
  apply Aux.fmap_ext
  intro k
  by_cases h : FDOM s k <;> simp [FUN_FMAP, Aux.M3PartA.fdom_finite, o_f, h, t_walkstar, encode_infer_t]

/- HOL4: t_wfs s ∧ (t_unify s t1 t2 = SOME sx) ⇒ t_wfs sx ∧ s ⊑ sx ∧ (t_walkstar sx t1 = t_walkstar sx t2) -/
theorem t_unify_unifier (s : fmap Nat infer_t.infer_t) (t1 t2 : infer_t.infer_t)
    (sx : fmap Nat infer_t.infer_t) :
    t_wfs s ∧ t_unify s t1 t2 = some sx → t_wfs sx ∧ SUBMAP s sx ∧ t_walkstar sx t1 = t_walkstar sx t2 := by
  rintro ⟨hw,hu⟩
  let sp := fmsp.fm2sp s
  have eq : fmsp.sp2fm sp = s := Aux.M3PartA.sp2fm_fm2sp _
  have hc : cwfs sp := Aux.M3PartA.tree_wfs hw
  rw [← eq,Aux.M3PartA.unify_tree] at hu
  cases h : cunify sp t1 t2 with
  | none => simp [h] at hu
  | some m =>
    obtain ⟨hw',hs,he⟩ := cunify_unifier sp t1 t2 m ⟨hc,h⟩
    simp [h] at hu
    subst sx
    refine ⟨Aux.M3PartA.finite_wfs hw', ?_, he⟩
    rw [← eq]
    apply (Aux.SUBMAP_iff _ _).2
    simp only [Aux.M3PartA.sp2fm_look]
    exact Aux.M3PartA.lookup_subspt sp m hs

/- HOL4: !P0 P1.
    (!s t1 t2.
       t_wfs s ∧
       (!ts1 ts2 tc2.
          t_walk s t1 = Infer_Tapp ts1 tc2 /\
          t_walk s t2 = Infer_Tapp ts2 tc2 ==>
          P1 s ts1 ts2) ==>
       P0 s t1 t2) /\
    (!s ts1 ts2.
       t_wfs s ∧
       (!t1 ts1' t2 ts2' s'.
          (ts1 = t1::ts1' /\ ts2 = t2::ts2') /\
          t_unify s t1 t2 = SOME s' ==>
          P1 s' ts1' ts2') /\
       (!t1 ts1' t2 ts2'.
          ts1 = t1::ts1' /\ ts2 = t2::ts2' ==> P0 s t1 t2) ==>
       P1 s ts1 ts2) ==>
    (!s t1 t2. t_wfs s ==> (t_wfs s ==> P0 s t1 t2)) /\
    (!s ts1 ts2. t_wfs s ==> (t_wfs s ⇒ P1 s ts1 ts2)) -/
theorem t_unify_strongind' :
    ∀ (P0 : fmap Nat infer_t.infer_t → infer_t.infer_t → infer_t.infer_t → Prop)
      (P1 : fmap Nat infer_t.infer_t → List infer_t.infer_t → List infer_t.infer_t → Prop),
      (∀ s t1 t2,
            t_wfs s ∧
                (∀ ts1 ts2 tc2,
                  t_walk s t1 = infer_t.Infer_Tapp ts1 tc2 ∧ t_walk s t2 = infer_t.Infer_Tapp ts2 tc2 →
                    P1 s ts1 ts2) →
              P0 s t1 t2) ∧
          (∀ s ts1 ts2,
            t_wfs s ∧
                (∀ t1 ts1' t2 ts2' s',
                    (ts1 = t1 :: ts1' ∧ ts2 = t2 :: ts2') ∧ t_unify s t1 t2 = some s' → P1 s' ts1' ts2') ∧
                  (∀ t1 ts1' t2 ts2', ts1 = t1 :: ts1' ∧ ts2 = t2 :: ts2' → P0 s t1 t2) →
              P1 s ts1 ts2) →
        (∀ s t1 t2, t_wfs s → t_wfs s → P0 s t1 t2) ∧ (∀ s ts1 ts2, t_wfs s → t_wfs s → P1 s ts1 ts2) := by
  intro P Q h
  apply t_unify_ind (fun s t u => t_wfs s → P s t u) (fun s a b => t_wfs s → Q s a b)
  constructor
  · intro s t u ih hw
    exact h.1 s t u ⟨hw, fun a b c he => ih a b c he hw⟩
  · rintro s a b ⟨h₁,h₂⟩ hw
    exact h.2 _ _ _ ⟨hw, fun t ts u us sx he => h₁ _ _ _ _ _ he (t_unify_unifier _ _ _ _ ⟨hw,he.2⟩).1,
      fun t ts u us he => h₂ _ _ _ _ he hw⟩

/- HOL4: ∀P0 P1.
    (∀s t1 t2.
       t_wfs s ∧ (∀ts1 ts2 tc2. t_walk s t1 = Infer_Tapp ts1 tc2 ∧ t_walk s t2 = Infer_Tapp ts2 tc2 ⇒ P1 s ts1 ts2) ⇒
       P0 s t1 t2) ∧
    (∀s ts1 ts2.
       t_wfs s ∧
       (∀t1 ts1' t2 ts2' s'. (ts1 = t1::ts1' ∧ ts2 = t2::ts2') ∧ t_unify s t1 t2 = SOME s' ⇒ P1 s' ts1' ts2') ∧
       (∀t1 ts1' t2 ts2'. ts1 = t1::ts1' ∧ ts2 = t2::ts2' ⇒ P0 s t1 t2) ⇒
       P1 s ts1 ts2) ⇒
    (∀s t1 t2. t_wfs s ⇒ P0 s t1 t2) ∧ ∀s ts1 ts2. t_wfs s ⇒ P1 s ts1 ts2 -/
theorem t_unify_strongind :
    ∀ (P0 : fmap Nat infer_t.infer_t → infer_t.infer_t → infer_t.infer_t → Prop)
      (P1 : fmap Nat infer_t.infer_t → List infer_t.infer_t → List infer_t.infer_t → Prop),
      (∀ s t1 t2,
            t_wfs s ∧
                (∀ ts1 ts2 tc2,
                  t_walk s t1 = infer_t.Infer_Tapp ts1 tc2 ∧ t_walk s t2 = infer_t.Infer_Tapp ts2 tc2 →
                    P1 s ts1 ts2) →
              P0 s t1 t2) ∧
          (∀ s ts1 ts2,
            t_wfs s ∧
                (∀ t1 ts1' t2 ts2' s',
                    (ts1 = t1 :: ts1' ∧ ts2 = t2 :: ts2') ∧ t_unify s t1 t2 = some s' → P1 s' ts1' ts2') ∧
                  (∀ t1 ts1' t2 ts2', ts1 = t1 :: ts1' ∧ ts2 = t2 :: ts2' → P0 s t1 t2) →
              P1 s ts1 ts2) →
        (∀ s t1 t2, t_wfs s → P0 s t1 t2) ∧ (∀ s ts1 ts2, t_wfs s → P1 s ts1 ts2) := by
  intro P Q h
  have r := t_unify_strongind' P Q h
  exact ⟨fun s a b w => r.1 s a b w w, fun s a b w => r.2 s a b w w⟩

/- HOL4: !s t.
  t_wfs s ⇒
  walkstar (encode_infer_t o_f s) (encode_infer_t t) =
  encode_infer_t (t_walkstar s t) -/
theorem encode_walkstar :
    ∀ s t,
      t_wfs s → walkstar.walkstar (o_f encode_infer_t s) (encode_infer_t t) = encode_infer_t (t_walkstar s t) := by
  intro s t hw
  induction t using t_walkstar_ind s hw with
  | _ t ih =>
    rw [Aux.M3PartA.walkstar_eq hw, encode_walk s hw, t_walkstar_eqn s hw]
    cases he : t_walk s t with
    | Infer_Tvar_db n => simp [encode_infer_t]
    | Infer_Tuvar n => simp [encode_infer_t]
    | Infer_Tapp ts tc =>
      have enc (l : List infer_t.infer_t) (hm : ∀ a ∈ l, MEM a ts) :
          walkstar.walkstar (o_f encode_infer_t s) (encode_infer_ts l) = encode_infer_ts (MAP (t_walkstar s) l) := by
        induction l with
        | nil => simp [encode_infer_ts, Aux.M3PartA.walkstar_const hw]
        | cons a l il =>
          simp only [MAP, List.map_cons, encode_infer_ts, Aux.M3PartA.walkstar_pair hw]
          rw [ih ts tc a ⟨he,hm a (by simp)⟩, il (fun b hb => hm b (by simp [hb]))]
      simp [encode_infer_t, Aux.M3PartA.walkstar_const hw, Aux.M3PartA.walkstar_pair hw, enc ts (fun _ h => h)]

/- HOL4: !t.(t_walkstar FEMPTY t = t) -/
theorem t_walkstar_FEMPTY :
    ∀ t, t_walkstar FEMPTY t = t := by
  have hw : t_wfs FEMPTY := by
    intro P ⟨x,hx⟩
    exact ⟨x,hx,fun y hy => by simp [subst.vR, FLOOKUP, o_f, FEMPTY] at hy⟩
  intro t
  apply @infer_t.infer_t.rec (fun u => t_walkstar FEMPTY u = u)
    (fun ts => MAP (t_walkstar FEMPTY) ts = ts)
  · intro n; rw [t_walkstar_eqn _ hw, t_walk_eqn.2.2]
  · intro ts tc ih
    rw [t_walkstar_eqn _ hw, t_walk_eqn.2.1]
    simp [ih]
  · intro n
    rw [t_walkstar_eqn _ hw, t_walk_eqn.1, t_vwalk_eqn _ hw]
    rfl
  · rfl
  · intro u ts hu hs
    change t_walkstar FEMPTY u :: MAP (t_walkstar FEMPTY) ts = _
    rw [hu, hs]

/- HOL4: !s1 s2. t_wfs s2 ∧ s1 ⊑ s2 ⇒ t_wfs s1 -/
theorem t_wfs_SUBMAP :
    ∀ s1 s2, t_wfs s2 ∧ SUBMAP s1 s2 → t_wfs s1 := by
  rintro s₁ s₂ ⟨hw,hs⟩ P hex
  obtain ⟨m,hm,hmin⟩ := hw P hex
  refine ⟨m,hm,fun b hb => hmin b ?_⟩
  change t_vR s₁ b m at hb
  change t_vR s₂ b m
  simp only [t_vR, subst.vR, FLOOKUP, o_f] at hb ⊢
  cases h : s₁.look m with
  | none => simp [FLOOKUP,h] at hb
  | some a =>
    have he := (Aux.SUBMAP_iff _ _).1 hs m a h
    simpa [he] using (show term.vars (encode_infer_t a) b by simpa [h] using hb)

/- HOL4: !s1 s2 t. s1 SUBMAP s2 ∧ t_wfs s2 ⇒ (t_walkstar s2 t = t_walkstar s2 (t_walkstar s1 t)) -/
theorem t_walkstar_SUBMAP :
    ∀ s1 s2 t, SUBMAP s1 s2 ∧ t_wfs s2 → t_walkstar s2 t = t_walkstar s2 (t_walkstar s1 t) := by
  rintro s sx t ⟨hs,hw⟩
  have hw₀ := t_wfs_SUBMAP s sx ⟨hw,hs⟩
  have same (u v) (he : t_walk sx u = t_walk sx v) : t_walkstar sx u = t_walkstar sx v := by
    rw [t_walkstar_eqn sx hw u, t_walkstar_eqn sx hw v, he]
  have hv (v) : t_walkstar sx (.Infer_Tuvar v) = t_walkstar sx (t_vwalk s v) := by
    induction v using t_vwalk_ind s hw₀ with
    | _ v ih =>
      rw [t_vwalk_eqn s hw₀]
      cases h : FLOOKUP s v with
      | none => rfl
      | some u =>
        have he : FLOOKUP sx v = some u := (Aux.SUBMAP_iff _ _).1 hs _ _ h
        cases u with
        | Infer_Tvar_db n =>
          apply same
          rw [t_walk_eqn.1,t_walk_eqn.2.2,t_vwalk_eqn sx hw,he]
        | Infer_Tapp ts tc =>
          apply same
          rw [t_walk_eqn.1,t_walk_eqn.2.1,t_vwalk_eqn sx hw,he]
        | Infer_Tuvar u =>
          apply Eq.trans _ (ih _ _ ⟨h,rfl⟩)
          apply same
          simp only [t_walk_eqn.1]
          rw [t_vwalk_eqn sx hw v, he]
  have ht (u) : t_walkstar sx u = t_walkstar sx (t_walk s u) := by
    cases u <;> simp only [t_walk_eqn.1,t_walk_eqn.2.1,t_walk_eqn.2.2]
    apply hv
  induction t using t_walkstar_ind s hw₀ with
  | _ t ih =>
    rw [t_walkstar_eqn s hw₀ t, ht t]
    cases he : t_walk s t with
    | Infer_Tvar_db => rfl
    | Infer_Tuvar => rfl
    | Infer_Tapp ts tc =>
      simp only [t_walkstar_eqn sx hw, t_walk_eqn.2.1]
      apply congrArg (fun us => infer_t.Infer_Tapp us tc)
      simp only [MAP,List.map_map]
      apply List.map_congr_left
      intro a ha
      exact ih ts tc a ⟨he,ha⟩

/- HOL4: !s x y. t_vR s y x = case FLOOKUP s x of SOME t => y IN t_vars t | _ => F -/
theorem t_vR_eqn {α : Type} :
    ∀ (s : fmap α infer_t.infer_t) x y,
      t_vR s y x ↔
        (match FLOOKUP s x with
        | none => False
        | some t => y ∈ t_vars t) := by
  intro s x y
  cases h : s.look x <;> simp [t_vR, subst.vR, FLOOKUP, o_f, h, t_vars] <;> rfl

/- HOL4: !s. t_wfs s = WF (t_vR s) -/
theorem t_wfs_eqn :
    ∀ s, t_wfs s ↔ WF (t_vR s) := by
  intro s; rfl

/- HOL4: !s. t_rangevars s = BIGUNION (IMAGE t_vars (FRANGE s)) -/
theorem t_rangevars_eqn {α : Type} :
    ∀ (s : fmap α infer_t.infer_t), t_rangevars s = BIGUNION (IMAGE t_vars (FRANGE s)) := by
  intro s
  funext x
  apply propext
  simp only [t_rangevars, subst.rangevars, t_vars, BIGUNION, IMAGE, FRANGE, Aux.M3PartA.fdom_map]
  have he (k) (hk : FDOM s k) : FAPPLY (o_f encode_infer_t s) k = encode_infer_t (FAPPLY s k) := by
    cases h : s.look k <;> simp_all [FDOM, FAPPLY, o_f]
  constructor
  · rintro ⟨_, ⟨_, rfl, k, hk, rfl⟩, hx⟩
    exact ⟨_, ⟨_,rfl,k,hk,rfl⟩, he k hk ▸ hx⟩
  · rintro ⟨_, ⟨_,rfl,k,hk,rfl⟩, hx⟩
    exact ⟨_, ⟨_,rfl,k,hk,rfl⟩, (he k hk).symm ▸ hx⟩

/- HOL4: (!x. t_vars (Infer_Tvar_db x) = {}) ∧
 (!ts tc. t_vars (Infer_Tapp ts tc) = BIGUNION (set (MAP t_vars ts))) ∧
 (!u. t_vars (Infer_Tuvar u) = {u}) -/
theorem t_vars_eqn :
    (∀ x, t_vars (infer_t.Infer_Tvar_db x) = EMPTY) ∧
      (∀ ts tc, t_vars (infer_t.Infer_Tapp ts tc) = BIGUNION (LIST_TO_SET (MAP t_vars ts))) ∧
        (∀ u, t_vars (infer_t.Infer_Tuvar u) = LIST_TO_SET [u]) := by
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · intro ts tc
    funext v
    simp only [t_vars, encode_infer_t, term.vars, UNION, EMPTY, false_or, vars_encode_infer_ts, BIGUNION, LIST_TO_SET, MAP]
    induction ts <;> simp_all [isvars, UNION, EMPTY, t_vars]
  · intro u
    funext v
    simp [t_vars, encode_infer_t, term.vars, LIST_TO_SET]

/- HOL4: t_wfs s ==> !v u. (t_vwalk s v = Infer_Tuvar u) ==> u NOTIN FDOM s -/
theorem t_vwalk_to_var (s : fmap Nat infer_t.infer_t) :
    t_wfs s → (∀ v u, t_vwalk s v = infer_t.Infer_Tuvar u → u ∉ FDOM s) := by
  intro hw
  apply t_vwalk_ind s hw
  intro v ih u he
  rw [t_vwalk_eqn s hw] at he
  cases h : FLOOKUP s v with
  | none =>
    simp [h] at he
    subst u
    change ¬ (s.look v).isSome = true
    simp [← show FLOOKUP s v = s.look v from rfl, h]
  | some t =>
    cases t <;> simp [h] at he
    exact ih _ _ ⟨h,rfl⟩ u he

/- HOL4: !s. t_wfs s ⇒
  !t x. x ∈ t_vars (t_walkstar s t) ⇒ x ∉ FDOM s -/
theorem t_walkstar_vars_notin :
    ∀ s, t_wfs s → (∀ t x, x ∈ t_vars (t_walkstar s t) → x ∉ FDOM s) := by
  intro s hw t
  induction t using t_walkstar_ind s hw with
  | _ t ih =>
    intro x hx
    rw [t_walkstar_eqn s hw] at hx
    cases he : t_walk s t with
    | Infer_Tvar_db => simp [he, t_vars_eqn.1, Aux.set_mem, EMPTY] at hx
    | Infer_Tapp ts tc =>
      simp only [he, t_vars_eqn.2.1, Aux.set_mem, BIGUNION, LIST_TO_SET, MAP, List.mem_map] at hx
      obtain ⟨_,⟨u,⟨v,hv,rfl⟩,rfl⟩,hx⟩ := hx
      exact ih ts tc v ⟨he,hv⟩ x hx
    | Infer_Tuvar u =>
      have eq : x = u := List.mem_singleton.mp (by simpa only [he, t_vars_eqn.2.2] using hx)
      subst x
      cases t <;> simp [t_walk_eqn.1,t_walk_eqn.2.1,t_walk_eqn.2.2] at he
      exact t_vwalk_to_var s hw _ u he

/- HOL4: !s. t_wfs s ⇒ ∀t. t_vars (t_walkstar s t) SUBSET t_vars t UNION BIGUNION (FRANGE (t_vars o_f s)) -/
theorem t_walkstar_vars_in :
    ∀ s, t_wfs s → (∀ t, SUBSET (t_vars (t_walkstar s t)) (UNION (t_vars t) (BIGUNION (FRANGE (o_f t_vars s))))) := by
  intro s hw t
  have wv (u : infer_t.infer_t) (k : Nat) (h : t_vars (t_walk s u) k) :
      t_vars u k ∨ BIGUNION (FRANGE (o_f t_vars s)) k := by
    cases u with
    | Infer_Tvar_db => exact Or.inl (by simpa [t_walk_eqn.2.2] using h)
    | Infer_Tapp => exact Or.inl (by simpa [t_walk_eqn.2.1] using h)
    | Infer_Tuvar v =>
      rw [t_walk_eqn.1] at h
      change term.vars (encode_infer_t _) k at h
      rw [← encode_vwalk s hw] at h
      rcases Aux.M3PartA.vwalk_range hw v with ⟨he,_⟩ | ⟨j,hj,hval⟩
      · rw [he] at h
        exact Or.inl h
      · rw [← hval] at h
        cases eq : s.look j with
        | none => simp [FDOM,o_f,eq] at hj
        | some a =>
          exact Or.inr ⟨t_vars a,⟨j,by simp [FDOM,o_f,eq],by simp [FAPPLY,o_f,eq]⟩,
            by simpa [FAPPLY,o_f,eq,t_vars] using h⟩
  induction t using t_walkstar_ind s hw with
  | _ t ih =>
    intro k hk
    rw [t_walkstar_eqn s hw] at hk
    cases he : t_walk s t with
    | Infer_Tvar_db | Infer_Tuvar =>
      apply wv
      simpa only [he] using hk
    | Infer_Tapp ts tc =>
      simp only [he, t_vars_eqn.2.1, Aux.set_mem, BIGUNION, LIST_TO_SET, MAP, List.mem_map] at hk
      obtain ⟨_,⟨_,⟨u,hu,rfl⟩,rfl⟩,hk⟩ := hk
      rcases ih ts tc u ⟨he,hu⟩ k hk with h | h
      · apply wv
        rw [he,t_vars_eqn.2.1]
        exact ⟨_,List.mem_map_of_mem hu,h⟩
      · exact Or.inr h

/- HOL4: ∀s. t_wfs s ⇒ ∀t. t_walkstar s (t_walkstar s t) = t_walkstar s t -/
theorem t_walkstar_idempotent :
    ∀ s, t_wfs s → (∀ t, t_walkstar s (t_walkstar s t) = t_walkstar s t) := by
  intro s hw t
  have fixed (u : infer_t.infer_t) (hf : ∀ v, v ∈ t_vars u → v ∉ FDOM s) : t_walkstar s u = u := by
    induction u using infer_t.infer_t.rec (motive_2 := fun l => (∀ a ∈ l, ∀ v, v ∈ t_vars a → v ∉ FDOM s) → MAP (t_walkstar s) l = l) with
    | Infer_Tvar_db n => rw [t_walkstar_eqn _ hw, t_walk_eqn.2.2]
    | Infer_Tapp ts tc ih =>
      rw [t_walkstar_eqn _ hw, t_walk_eqn.2.1]
      apply congrArg (fun l => infer_t.Infer_Tapp l tc)
      apply ih
      intro a h v hv
      apply hf v
      rw [t_vars_eqn.2.1]
      exact ⟨_, List.mem_map_of_mem h, hv⟩
    | Infer_Tuvar v =>
      have hn := hf v (show v ∈ t_vars (.Infer_Tuvar v) from rfl)
      change ¬ (s.look v).isSome = true at hn
      cases e : s.look v <;> simp_all [t_walkstar_eqn s hw, t_walk_eqn.1,t_vwalk_eqn s hw,FLOOKUP]
    | nil => intros; rfl
    | cons a l ia il =>
      rename_i h
      change t_walkstar s a :: MAP (t_walkstar s) l = _
      rw [ia (h _ (by simp)), il (fun u hu => h u (by simp [hu]))]
  exact fixed _ (t_walkstar_vars_notin s hw t)

/- HOL4: !s1 s2 t1 t2.
  t_wfs s1 ∧
  (t_unify s1 t1 t2 = SOME s2)
  ⇒
  (t_walkstar s2 t1 = t_walkstar s2 t2) -/
theorem t_unify_apply :
    ∀ s1 s2 t1 t2, t_wfs s1 ∧ t_unify s1 t1 t2 = some s2 → t_walkstar s2 t1 = t_walkstar s2 t2 := by
  intro s sx a b h
  exact (t_unify_unifier s a b sx h).2.2

/- HOL4: !s1 s2 t1' t2' t1 t2.
  t_wfs s1 ∧
  (t_unify s1 t1' t2' = SOME s2) ∧
  (t_walkstar s1 t1 = t_walkstar s1 t2)
  ⇒
  (t_walkstar s2 t1 = t_walkstar s2 t2) -/
theorem t_unify_apply2 :
    ∀ s1 s2 t1' t2' t1 t2,
      t_wfs s1 ∧ t_unify s1 t1' t2' = some s2 ∧ t_walkstar s1 t1 = t_walkstar s1 t2 →
        t_walkstar s2 t1 = t_walkstar s2 t2 := by
  rintro s sx a b t u ⟨hw, hu, he⟩
  obtain ⟨hw', hs, _⟩ := t_unify_unifier _ _ _ _ ⟨hw, hu⟩
  rw [t_walkstar_SUBMAP s sx t ⟨hs, hw'⟩, he, ← t_walkstar_SUBMAP s sx u ⟨hs, hw'⟩]

/- HOL4: !s1 t1 t2 s2.
  t_wfs s1 ∧
  (t_unify s1 t1 t2 = SOME s2)
  ⇒
  t_wfs s2 -/
theorem t_unify_wfs :
    ∀ s1 t1 t2 s2, t_wfs s1 ∧ t_unify s1 t1 t2 = some s2 → t_wfs s2 := by
  intro s a b sx h
  exact (t_unify_unifier s a b sx h).1

/- HOL4: !t. FINITE (t_rangevars t) -/
theorem finite_t_rangevars {α : Type} :
    ∀ (t : fmap α infer_t.infer_t), FINITE (t_rangevars t) := by
  intro s
  exact Aux.M3PartA.finite_fmap_vars _

/- HOL4: !s idx ts tc.
  t_wfs s ⇒
  (t_walkstar s (Infer_Tvar_db idx) = Infer_Tvar_db idx) ∧
  (t_walkstar s (Infer_Tapp ts tc) = Infer_Tapp (MAP (t_walkstar s) ts) tc) -/
theorem t_walkstar_eqn1 :
    ∀ s idx ts tc,
      t_wfs s →
        t_walkstar s (infer_t.Infer_Tvar_db idx) = infer_t.Infer_Tvar_db idx ∧
          t_walkstar s (infer_t.Infer_Tapp ts tc) = infer_t.Infer_Tapp (MAP (t_walkstar s) ts) tc := by
  intro s idx ts tc h
  constructor <;> rw [t_walkstar_eqn s h] <;> simp [t_walk_eqn.2.1, t_walk_eqn.2.2]

/- HOL4: !s uv tvs. t_wfs s ⇒ ~t_oc s (Infer_Tvar_db tvs) uv -/
theorem oc_tvar_db :
    ∀ s uv tvs, t_wfs s → ¬t_oc s (infer_t.Infer_Tvar_db tvs) uv := by
  intro s uv tvs h
  rw [t_oc_eqn s h, t_walk_eqn.2.2]
  simp

/- HOL4: !s uv tc. t_wfs s ⇒ ~t_oc s (Infer_Tapp [] tc) uv -/
theorem oc_unit :
    ∀ s uv tc, t_wfs s → ¬t_oc s (infer_t.Infer_Tapp [] tc) uv := by
  intro s uv tc h
  rw [t_oc_eqn s h, t_walk_eqn.2.1]
  exact id

/- HOL4: !e l f.
  MEM e l ∧ set (MAP f l) = {{}}
  ⇒
  (f e = {}) -/
theorem no_vars_lem {α β : Type} :
    ∀ e l (f : α → HOL.set β), MEM e l ∧ LIST_TO_SET (MAP f l) = LIST_TO_SET [EMPTY] → f e = EMPTY := by
  rintro e l f ⟨hm, he⟩
  have h : LIST_TO_SET (MAP f l) (f e) := List.mem_map_of_mem hm
  rw [he] at h
  exact List.mem_singleton.mp h

/- HOL4: !s. t_wfs s ⇒
   !n s'. t_wfs (s |++ s') ∧
         DISJOINT (FDOM s) (FDOM (FEMPTY |++ s')) ∧
         (!n'. t_vwalk s n ≠ Infer_Tuvar n')
         ⇒
         t_vwalk (s |++ s') n = t_vwalk s n -/
theorem no_vars_extend_subst_vwalk :
    ∀ s,
      t_wfs s →
        (∀ n s',
          t_wfs (FUPDATE_LIST s s') ∧
              DISJOINT (FDOM s) (FDOM (FUPDATE_LIST FEMPTY s')) ∧ (∀ n', t_vwalk s n ≠ infer_t.Infer_Tuvar n') →
            t_vwalk (FUPDATE_LIST s s') n = t_vwalk s n) := by
  intro s hw
  apply t_vwalk_ind s hw
  intro v ih xs h
  obtain ⟨hw',hd,hn⟩ := h
  have hs := (Aux.SUBMAP_iff _ _).1 (Aux.M3PartA.update_list_extends hd)
  rw [t_vwalk_eqn s hw] at hn ⊢
  rw [t_vwalk_eqn _ hw']
  cases he : FLOOKUP s v with
  | none => simp [he] at hn
  | some t =>
    have h' : FLOOKUP (FUPDATE_LIST s xs) v = some t := hs _ _ he
    rw [h']
    cases t with
    | Infer_Tvar_db => rfl
    | Infer_Tapp => rfl
    | Infer_Tuvar u => exact ih _ _ ⟨he,rfl⟩ xs ⟨hw',hd,by simpa [he] using hn⟩

/- HOL4: !s. t_wfs s ⇒
  !t s'. t_wfs (s |++ s') ∧
         DISJOINT (FDOM s) (FDOM (FEMPTY |++ s')) ∧
         (t_vars (t_walkstar s t) = {})
         ⇒
         t_walkstar (s |++ s') t = t_walkstar s t -/
theorem no_vars_extend_subst :
    ∀ s,
      t_wfs s →
        (∀ t s',
          t_wfs (FUPDATE_LIST s s') ∧
              DISJOINT (FDOM s) (FDOM (FUPDATE_LIST FEMPTY s')) ∧ t_vars (t_walkstar s t) = EMPTY →
            t_walkstar (FUPDATE_LIST s s') t = t_walkstar s t) := by
  rintro s hw t xs ⟨hw',hd,hfree⟩
  have hs := Aux.M3PartA.update_list_extends hd
  rw [t_walkstar_SUBMAP s _ t ⟨hs,hw'⟩]
  generalize he : t_walkstar s t = u at hfree ⊢
  clear he
  induction u using infer_t.infer_t.rec (motive_2 := fun l =>
      (∀ a ∈ l, t_vars a = EMPTY) → MAP (t_walkstar (FUPDATE_LIST s xs)) l = l) with
  | Infer_Tvar_db n => exact (t_walkstar_eqn1 _ n [] 0 hw').1
  | Infer_Tapp l tc ih =>
    rw [(t_walkstar_eqn1 _ 0 l tc hw').2]
    apply congrArg (fun ts => infer_t.Infer_Tapp ts tc)
    apply ih
    intro a ha
    funext v
    apply propext
    constructor
    · intro hv
      have h : t_vars (.Infer_Tapp l tc) v := by rw [t_vars_eqn.2.1]; exact ⟨_,List.mem_map_of_mem ha,hv⟩
      rw [hfree] at h
      exact h
    · exact False.elim
  | Infer_Tuvar u =>
    have h : t_vars (.Infer_Tuvar u) u := rfl
    rw [hfree] at h
    exact False.elim h
  | nil => intros; rfl
  | cons a l ia il =>
    rename_i h
    change t_walkstar _ a :: MAP _ l = _
    rw [ia (h a (by simp)),il (fun x hx => h x (by simp [hx]))]

/- HOL4: t_wfs s ⇒
  !n. t_walk s (t_vwalk s n) = t_vwalk s n -/
theorem t_walk_vwalk_id (s : fmap Nat infer_t.infer_t) :
    t_wfs s → (∀ n, t_walk s (t_vwalk s n) = t_vwalk s n) := by
  intro hw n
  cases he : t_vwalk s n with
  | Infer_Tvar_db => apply t_walk_eqn.2.2
  | Infer_Tapp => apply t_walk_eqn.2.1
  | Infer_Tuvar u =>
    have hn := t_vwalk_to_var s hw n u he
    have hl : FLOOKUP s u = none := by
      change ¬ (s.look u).isSome = true at hn
      cases h : s.look u <;> simp_all [FLOOKUP]
    rw [t_walk_eqn.1, t_vwalk_eqn s hw, hl]

/- HOL4: t_wfs s ⇒
  t_walk s (t_walk s h) = t_walk s h -/
theorem t_walk_walk_id (s : fmap Nat infer_t.infer_t) (h : infer_t.infer_t) :
    t_wfs s → t_walk s (t_walk s h) = t_walk s h := by
  intro hw
  cases h <;> simp [t_walk_eqn.1, t_walk_eqn.2.1, t_walk_eqn.2.2, t_walk_vwalk_id s hw]

/- HOL4: t_wfs s ∧ t_wfs s2 ∧
  t_walkstar s2 (t_walkstar s t1) = t_walkstar s2 (t_walkstar s t2)
  ⇒
  ?sx. t_unify s t1 t2 = SOME sx -/
theorem eqs_t_unify (s s2 : fmap Nat infer_t.infer_t) (t1 t2 : infer_t.infer_t) :
    t_wfs s ∧ t_wfs s2 ∧ t_walkstar s2 (t_walkstar s t1) = t_walkstar s2 (t_walkstar s t2) →
      (∃ sx, t_unify s t1 t2 = some sx) := by
  rintro ⟨hs,hk,he⟩
  let m := o_f encode_infer_t s
  let k := o_f encode_infer_t s2
  let f := fun v => walkstar.walkstar k (walkstar.walkstar m (.Var v))
  have eq : Aux.M3PartA.evalTerm f (encode_infer_t t1) = Aux.M3PartA.evalTerm f (encode_infer_t t2) := by
    simpa [f,k,m,Aux.M3PartA.norm_comp hs hk,encode_walkstar _ _ hs,encode_walkstar _ _ hk] using congrArg encode_infer_t he
  obtain ⟨n,hn,_⟩ := (Aux.M3PartA.unify_models m (encode_infer_t t1) (encode_infer_t t2) hs f).2
    ⟨Aux.M3PartA.norm_comp_models hs hk,eq⟩
  exact ⟨_,congrArg (Option.map (o_f decode_infer_t)) hn⟩

/- HOL4: !s t1 t2 sx s2.
  t_wfs s ∧ (t_unify s t1 t2 = SOME sx) ∧ t_wfs s2 ∧
  (t_walkstar s2 (t_walkstar s t1)) = t_walkstar s2 (t_walkstar s t2)
  ⇒
  ∀t. t_walkstar s2 (t_walkstar sx t) = t_walkstar s2 (t_walkstar s t) -/
theorem t_unify_mgu :
    ∀ s t1 t2 sx s2,
      t_wfs s ∧
          t_unify s t1 t2 = some sx ∧
            t_wfs s2 ∧ t_walkstar s2 (t_walkstar s t1) = t_walkstar s2 (t_walkstar s t2) →
        (∀ t, t_walkstar s2 (t_walkstar sx t) = t_walkstar s2 (t_walkstar s t)) := by
  rintro s t u n k ⟨hs,hu,hk,he⟩ a
  have hn := (t_unify_unifier _ _ _ _ ⟨hs,hu⟩).1
  have h := encode_unify _ _ _ s t u ⟨rfl,rfl,rfl,hs⟩
  rw [hu] at h
  apply (encode_infer_t_11.1 _ _).1
  have eq := Aux.M3PartA.norm_factors hs hk h
    (by simpa only [encode_walkstar _ _ hs,encode_walkstar _ _ hk] using congrArg encode_infer_t he) (encode_infer_t a)
  simpa only [encode_walkstar _ _ hs,encode_walkstar _ _ hn,encode_walkstar _ _ hk] using eq

/- HOL4: t_wfs s
  ⇒
  (uv ∉ FDOM s ⇔  t_walkstar s (Infer_Tuvar uv) = Infer_Tuvar uv) -/
theorem t_walkstar_tuvar_props (s : fmap Nat infer_t.infer_t) (uv : Nat) :
    t_wfs s → (uv ∉ FDOM s ↔ t_walkstar s (infer_t.Infer_Tuvar uv) = infer_t.Infer_Tuvar uv) := by
  intro hw
  constructor
  · intro hn
    change ¬ (s.look uv).isSome = true at hn
    cases e : s.look uv <;> simp_all [t_walkstar_eqn s hw,t_walk_eqn.1,t_vwalk_eqn s hw,FLOOKUP]
  · intro he
    apply t_walkstar_vars_notin s hw (.Infer_Tuvar uv)
    rw [he]
    rfl

/- HOL4: t_wfs s ⇒ t_compat s s -/
theorem t_compat_refl (s : fmap Nat infer_t.infer_t) :
    t_wfs s → t_compat s s := by
  exact fun h => ⟨h, h, t_walkstar_idempotent s h⟩

/- HOL4: t_compat a b ∧ t_compat b c ⇒ t_compat a c -/
theorem t_compat_trans (a b c : fmap Nat infer_t.infer_t) :
    t_compat a b ∧ t_compat b c → t_compat a c := by
  rintro ⟨⟨ha, _, hab⟩, ⟨_, hc, hbc⟩⟩
  exact ⟨ha, hc, fun t => by rw [← hbc, hab, hbc]⟩

/- HOL4: t_wfs s' ∧ s SUBMAP s' ⇒ t_compat s s' -/
theorem SUBMAP_t_compat (s' s : fmap Nat infer_t.infer_t) :
    t_wfs s' ∧ SUBMAP s s' → t_compat s s' := by
  rintro ⟨h, hs⟩
  exact ⟨t_wfs_SUBMAP _ _ ⟨h,hs⟩, h, fun t => (t_walkstar_SUBMAP _ _ t ⟨hs,h⟩).symm⟩

/- HOL4: !s t1 t2 sx.
    t_compat s sx ∧ (t_walkstar sx t1 = t_walkstar sx t2)
    ⇒
    ?si. (t_unify s t1 t2 = SOME si) ∧ t_compat si sx -/
theorem t_compat_eqs_t_unify :
    ∀ s t1 t2 sx,
      t_compat s sx ∧ t_walkstar sx t1 = t_walkstar sx t2 → (∃ si, t_unify s t1 t2 = some si ∧ t_compat si sx) := by
  rintro s a b sx ⟨⟨hw, hw', hc⟩, he⟩
  have eqs : t_walkstar sx (t_walkstar s a) = t_walkstar sx (t_walkstar s b) := by rw [hc, hc, he]
  obtain ⟨si, hi⟩ := eqs_t_unify s sx a b ⟨hw, hw', eqs⟩
  exact ⟨si, hi, (t_unify_unifier _ _ _ _ ⟨hw, hi⟩).1, hw', fun t =>
    (t_unify_mgu s a b si sx ⟨hw, hi, hw', eqs⟩ t).trans (hc t)⟩

end unify

end
