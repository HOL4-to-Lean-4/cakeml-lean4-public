import CakeML.Basis.Programs
import CakeML.Translator.MlProg
noncomputable section
namespace Aux.M7PartB
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate evaluateProps ml_prog Aux.Programs
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
variable {φ : Type}

structure Segment (e : sem_env v) (s : state φ) where
  code : List dec
  env : sem_env v
  st : state φ
  valid : Decls e s code env st

def nameChars : mlstring → HOL.string | .implode s => s

def namesOk : List mlstring → Bool
  | [] => true
  | x :: xs => !(xs.map nameChars).contains (nameChars x) && namesOk xs

theorem distinctNames (ns : List mlstring) (h : namesOk ns = true) : ALL_DISTINCT ns := by
  induction ns with
  | nil => trivial
  | cons x xs ih =>
    simp [namesOk] at h
    exact ⟨fun hx => h.1 x hx rfl,ih h.2⟩

def declCheck : dec → Bool
  | .Dlet _ (.Pvar _) (.Fun ..) | .Dlet _ (.Pvar _) (.Lit _) => true
  | .Dletrec _ fs => namesOk (fs.map Prod.fst)
  | .Dtype _ ds => ds.all fun d => namesOk (d.2.2.map Prod.fst)
  | .Dtabbrev .. | .Dexn .. => true
  | _ => false

theorem ctorCheck (ds : List (List tvarN × mlstring × List (mlstring × List ast_t)))
    (h : ds.all (fun d => namesOk (d.2.2.map Prod.fst)) = true) : EVERY check_dup_ctors ds := by
  induction ds with
  | nil => trivial
  | cons d ds ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    refine ⟨?_, ih h.2⟩
    obtain ⟨ts,n,cs⟩ := d
    simp only [check_dup_ctors,FOLDR,if_true]
    have eq : cs.foldr (fun p l => p.1 :: l) [] = cs.map Prod.fst := by
      clear h
      induction cs <;> simp_all
    rw [eq]
    exact distinctNames _ h.1

def basic {e : sem_env v} {s : state φ} : (d : dec) → declCheck d = true → Segment e s
  | .Dlet l (.Pvar x) (.Fun y t), _ =>
    ⟨[Dlet l (Pvar x) (Fun y t)], write x (Closure e y t) empty_env, s,
      (Decls_Dlet ..).mpr ⟨by simp [no_ptr_eq],_,⟨rfl,0,0,by simp [evaluate]⟩,rfl⟩⟩
  | .Dlet l (.Pvar x) (.Lit y), _ =>
    ⟨[Dlet l (Pvar x) (Lit y)], write x (Litv y) empty_env, s,
      (Decls_Dlet ..).mpr ⟨by simp [no_ptr_eq],_,⟨rfl,0,0,by simp [evaluate]⟩,rfl⟩⟩
  | .Dletrec l fs, h =>
    ⟨[Dletrec l fs], write_rec fs e empty_env, s,
      (Decls_Dletrec ..).mpr ⟨rfl,distinctNames _ h,rfl⟩⟩
  | .Dtype l ds, h =>
    ⟨[Dtype l ds],write_tdefs s.next_type_stamp ds empty_env,
      {s with next_type_stamp := s.next_type_stamp + LENGTH ds},
      (Decls_Dtype ..).mpr ⟨ctorCheck ds h,rfl,rfl⟩⟩
  | .Dtabbrev l xs n t, _ =>
    ⟨[Dtabbrev l xs n t],empty_env,s,(Decls_Dtabbrev ..).mpr ⟨rfl,rfl⟩⟩
  | .Dexn l n ts, _ =>
    ⟨[Dexn l n ts],write_cons n (LENGTH ts,ExnStamp s.next_exn_stamp) empty_env,
      {s with next_exn_stamp := s.next_exn_stamp + 1},(Decls_Dexn ..).mpr ⟨rfl,rfl⟩⟩
  | _, _ => ⟨[], empty_env, s, (Decls_NIL _ _ () () _ _).mpr ⟨rfl,rfl⟩⟩


variable {e a b c : sem_env v} {s t u w : state φ} {xs ys zs : List dec}

theorem startDecls (e : sem_env v) (s : state φ) : Decls e s [] empty_env s :=
  (Decls_NIL _ _ () () _ _).mpr ⟨rfl,rfl⟩

theorem enterDecls (_ : Decls e s xs a t) : Decls (merge_env a e) t [] empty_env t :=
  startDecls _ _

theorem extendDecls (out : sem_env v) (h : Decls e s xs a t)
    (g : Decls (merge_env a e) t ys b u) (he : merge_env b a = out) :
    Decls e s (xs ++ ys) out u :=
  (Decls_APPEND ..).mpr ⟨_,_,_,h,g,he.symm⟩

theorem stepDecl (d : dec) (out : sem_env v) (h : Decls e s xs a t)
    (ok : declCheck d = true)
    (hc : (basic (e := merge_env a e) (s := t) d ok).code = [d])
    (he : merge_env (basic (e := merge_env a e) (s := t) d ok).env a = out) :
    Decls e s (xs ++ [d]) out (basic (e := merge_env a e) (s := t) d ok).st :=
  hc ▸ extendDecls out h (basic d ok).valid he

theorem finishLocal (out : sem_env v) (h : Decls e s xs a t)
    (g : Decls (merge_env a e) t ys b u)
    (k : Decls (merge_env b (merge_env a e)) u zs c w)
    (he : merge_env c a = out) :
    Decls e s (xs ++ [Dlocal ys zs]) out w :=
  extendDecls out h (Decls_Dlocal _ _ _ _ _ _ _ _ g k) he

theorem finishModule (out : sem_env v) (name : mlstring) (h : Decls e s xs a t)
    (g : Decls (merge_env a e) t ys b u)
    (he : merge_env (write_mod name b empty_env) a = out) :
    Decls e s (xs ++ [Dmod name ys]) out u :=
  extendDecls out h ((Decls_Dmod ..).mpr ⟨_,_,g,rfl,rfl⟩) he

end Aux.M7PartB
