import CakeML.Compiler.Repl.ReplInitTypesDefs

/-! Proof of `repl_init_types.repl_init_types_eq`, written by an AI prover (milestone 22). The functions that compute the table of type names get computable copies here, each proved equal to the original, and Lean's kernel computes the table. -/

set_option autoImplicit false
set_option linter.unusedVariables false


noncomputable section

namespace repl_init_types.Short
/-- local, because another module of the library derives the same instance -/
local instance decMl : DecidableEq mlstring.mlstring
  | .implode a, .implode b => decidable_of_iff (a = b) (by simp)
open HOL sptree addPrintVals
open infer (inf_env)
open infer_t (Infer_Tapp Infer_Tvar_db infer_t)
open mlstring (implode mlstring)
open typeSystem (Tapp Tvar t)

abbrev Id := «namespace».id mlstring mlstring

/-! ### association lists and namespaces -/

def al {β : Type} : List (mlstring × β) → mlstring → Option β
  | [], _ => none
  | (x, y) :: t, q => if x = q then some y else al t q

theorem al_eq {β : Type} (l : List (mlstring × β)) (q : mlstring) : ALOOKUP l q = al l q := by
  induction l with
  | nil => rfl
  | cons h t ih =>
    obtain ⟨x, y⟩ := h
    by_cases e : x = q <;> simp [ALOOKUP, al, e, ih]

def look {v : Type} : «namespace».namespace mlstring mlstring v → Id → Option v
  | «namespace».Bind v _, «namespace».Short n => al v n
  | «namespace».Bind _ m, «namespace».Long mn id =>
    match al m mn with
    | none => none
    | some env => look env id

theorem look_eq {v : Type} (i : Id) (e : «namespace».namespace mlstring mlstring v) :
    «namespace».nsLookup e i = look e i := by
  induction i generalizing e with
  | Short n => cases e; simp only [«namespace».nsLookup, look, al_eq]
  | Long mn i ih =>
    cases e; simp only [«namespace».nsLookup, look, al_eq]
    split <;> simp_all

def lookMod {v : Type} : «namespace».namespace mlstring mlstring v → List mlstring →
    Option («namespace».namespace mlstring mlstring v)
  | e, [] => some e
  | «namespace».Bind _ m, mn :: path =>
    match al m mn with
    | none => none
    | some env => lookMod env path

theorem lookMod_eq {v : Type} (p : List mlstring) (e : «namespace».namespace mlstring mlstring v) :
    «namespace».nsLookupMod e p = lookMod e p := by
  induction p generalizing e with
  | nil => cases e; simp only [«namespace».nsLookupMod, lookMod]
  | cons mn p ih =>
    cases e; simp only [«namespace».nsLookupMod, lookMod, al_eq]
    split <;> simp_all

def addC {v : Type} : Id → v → «namespace».namespace mlstring mlstring v → «namespace».namespace mlstring mlstring v
  | «namespace».Short nm, x, ns => «namespace».nsBind nm x ns
  | «namespace».Long mnm id, x, ns =>
    let m := match lookMod ns [mnm] with
      | none => «namespace».nsEmpty
      | some m => m
    «namespace».nsAppend («namespace».nsLift mnm (addC id x m)) ns

theorem addC_eq {v : Type} (i : Id) (x : v) (ns : «namespace».namespace mlstring mlstring v) :
    add_to_namespace i x ns = addC i x ns := by
  induction i generalizing ns with
  | Short n => simp only [add_to_namespace, addC]
  | Long mn i ih =>
    simp only [add_to_namespace, addC, lookMod_eq]
    rw [ih]
    cases lookMod ns [mn] <;> rfl

def mkC {v : Type} : List (Id × v) → «namespace».namespace mlstring mlstring v
  | [] => «namespace».nsEmpty
  | (i, x) :: l => addC i x (mkC l)

theorem mkC_eq {v : Type} (l : List (Id × v)) : mk_namespace l = mkC l := by
  unfold mk_namespace
  induction l with
  | nil => simp only [mk_namespace_aux, mkC]
  | cons h l ih =>
    obtain ⟨i, x⟩ := h
    simp only [mk_namespace_aux, mkC, ih, addC_eq]

/-! ### sptree -/

def evenB : Nat → Bool
  | 0 => true
  | n + 1 => !evenB n

theorem evenB_iff (n : Nat) : EVEN n ↔ evenB n = true := by
  induction n with
  | zero => simp [EVEN, evenB]
  | succ n ih => simp [EVEN, evenB, ih]

def lookC {α : Type} : spt α → Nat → Option α
  | LN, _ => none
  | LS a, k => if k = 0 then some a else none
  | BN t1 t2, k => if k = 0 then none else if evenB k then lookC t1 ((k - 1) / 2) else lookC t2 ((k - 1) / 2)
  | BS t1 a t2, k => if k = 0 then some a else if evenB k then lookC t1 ((k - 1) / 2) else lookC t2 ((k - 1) / 2)

theorem lookC_eq {α : Type} (s : spt α) (k : Nat) : lookup k s = lookC s k := by
  induction s generalizing k with
  | LN => simp only [lookup, lookC]
  | LS a => simp only [lookup, lookC]
  | BN t1 t2 h1 h2 =>
    by_cases e : evenB k = true <;> simp [lookup, lookC, evenB_iff, e, h1, h2]
  | BS t1 a t2 h1 h2 =>
    by_cases e : evenB k = true <;> simp [lookup, lookC, evenB_iff, e, h1, h2]

def insC {α : Type} : Nat → Nat → α → spt α → spt α
  | 0, k, a, t => sptree.insert k a t
  | f + 1, k, a, LN => if k = 0 then LS a
          else if evenB k then BN (insC f ((k - 1) / 2) a LN) LN
          else BN LN (insC f ((k - 1) / 2) a LN)
  | f + 1, k, a, LS a' => if k = 0 then LS a
             else if evenB k then BS (insC f ((k - 1) / 2) a LN) a' LN
             else BS LN a' (insC f ((k - 1) / 2) a LN)
  | f + 1, k, a, BN t1 t2 => if k = 0 then BS t1 a t2
                else if evenB k then BN (insC f ((k - 1) / 2) a t1) t2
                else BN t1 (insC f ((k - 1) / 2) a t2)
  | f + 1, k, a, BS t1 a' t2 => if k = 0 then BS t1 a t2
                   else if evenB k then BS (insC f ((k - 1) / 2) a t1) a' t2
                   else BS t1 a' (insC f ((k - 1) / 2) a t2)

theorem insC_eq {α : Type} (f k : Nat) (a : α) (s : spt α) : sptree.insert k a s = insC f k a s := by
  induction f generalizing k s with
  | zero => simp only [insC]
  | succ f ih =>
    cases s <;> rw [sptree.insert] <;> simp only [insC, evenB_iff, ← ih]

def auxC {α : Type} : Nat → List (Nat × spt α) → List (Nat × α) → List (Nat × spt α) → List (Nat × spt α) → Bool →
    Nat × List (Nat × spt α) × List (Nat × α) × Bool
  | i, [], c, r, l, rep => (i, r.reverse ++ l.reverse, c, rep)
  | i, (j, LN) :: ys, c, r, l, rep =>
    auxC (i + j) ys c (spts_to_alist_add_pause j r) (spts_to_alist_add_pause j l) rep
  | i, (j, s) :: ys, c, r, l, rep =>
    auxC (i + j) ys ((match spt_center s with | none => [] | some x => [(i, x)]) ++ c)
      ((j, spt_right s) :: r) ((j, spt_left s) :: l) true

theorem auxC_eq {α : Type} (xs : List (Nat × spt α)) (i : Nat) (c : List (Nat × α)) (r l : List (Nat × spt α))
    (rep : Prop) (b : Bool) (h : rep = (b = true)) :
    spts_to_alist_aux i xs c r l rep =
      ((auxC i xs c r l b).1, (auxC i xs c r l b).2.1, (auxC i xs c r l b).2.2.1, (auxC i xs c r l b).2.2.2 = true) := by
  induction xs generalizing i c r l rep b with
  | nil => simp [spts_to_alist_aux, auxC, h]
  | cons hd ys ih =>
    obtain ⟨j, s⟩ := hd
    cases s with
    | LN =>
      simp only [spts_to_alist_aux, auxC, isEmpty, if_true]
      exact ih _ _ _ _ _ _ h
    | LS a =>
      rw [spts_to_alist_aux, if_neg (by simp [isEmpty])]
      simp only [auxC]
      exact ih _ _ _ _ _ _ (by simp)
    | BN a b' =>
      rw [spts_to_alist_aux, if_neg (by simp [isEmpty])]
      simp only [auxC]
      exact ih _ _ _ _ _ _ (by simp)
    | BS a x b' =>
      rw [spts_to_alist_aux, if_neg (by simp [isEmpty])]
      simp only [auxC]
      exact ih _ _ _ _ _ _ (by simp)

def fuelC {α : Type} : Nat → Nat → List (Nat × spt α) → List (Nat × α) → Option (List (Nat × α))
  | 0, _, _, _ => none
  | f + 1, i, xs, c =>
    let p := auxC i xs c [] [] false
    if p.2.2.2 then fuelC f p.1 p.2.1 p.2.2.1 else some p.2.2.1.reverse

theorem fuelC_eq {α : Type} (f i : Nat) (xs : List (Nat × spt α)) (c : List (Nat × α)) :
    Aux.spts_to_alist_fuel f i xs c = fuelC f i xs c := by
  induction f generalizing i xs c with
  | zero => rfl
  | succ f ih =>
    simp only [Aux.spts_to_alist_fuel, fuelC]
    rw [auxC_eq xs i c [] [] False false (by simp)]
    simp only
    split <;> simp [ih]

theorem fuel_det {α : Type} (a b i : Nat) (xs : List (Nat × spt α)) (c r s : List (Nat × α))
    (h1 : fuelC a i xs c = some r) (h2 : fuelC b i xs c = some s) : r = s := by
  induction a generalizing b i xs c with
  | zero => simp [fuelC] at h1
  | succ a ih =>
    cases b with
    | zero => simp [fuelC] at h2
    | succ b =>
      simp only [fuelC] at h1 h2
      split at h1
      · rename_i e
        rw [if_pos e] at h2
        exact ih _ _ _ _ h1 h2
      · rename_i e
        rw [if_neg e] at h2
        exact Option.some.inj (h1.symm.trans h2)

def sortedC {α : Type} (s : spt α) : List (Nat × α) := (fuelC 100 0 [(1, s)] []).getD []

theorem sorted_eq {α : Type} (s : spt α) (h : (fuelC 100 0 [(1, s)] []).isSome = true) :
    toSortedAList s = sortedC s := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 h
  have hs : sortedC s = r := by simp [sortedC, hr]
  rw [hs]
  unfold toSortedAList spts_to_alist
  have hex : ∃ x, ∃ fuel, Aux.spts_to_alist_fuel fuel 0 [(1, s)] [] = some x := ⟨r, 100, by rw [fuelC_eq]; exact hr⟩
  obtain ⟨f, hf⟩ := Classical.epsilon_spec hex
  rw [fuelC_eq] at hf
  exact fuel_det _ _ _ _ _ _ _ hf hr

/-! ### the functions of addPrintVals -/

def tvs : List t → List mlstring → Bool
  | [], [] => true
  | Tvar a :: ts, x :: xs => decide (a = x) && tvs ts xs
  | _, _ => false

theorem tvs_iff (ts : List t) (xs : List mlstring) : ts = MAP Tvar xs ↔ tvs ts xs = true := by
  induction ts generalizing xs with
  | nil => cases xs <;> simp [tvs, MAP]
  | cons h ts ih =>
    cases xs with
    | nil => cases h <;> simp [tvs, MAP]
    | cons x xs =>
      have ih' := ih xs
      cases h <;> simp [tvs, MAP] at ih' ⊢
      simp [ih']

def infoId : List mlstring × t → Option Nat
  | (xs, Tapp ts id) => if tvs ts xs then some id else none
  | (_, _) => none

theorem infoId_eq : t_info_id = infoId := by
  funext p
  obtain ⟨xs, x⟩ := p
  cases x with
  | Tvar a => simp only [t_info_id, infoId]
  | Tvar_db a => simp only [t_info_id, infoId]
  | Tapp ts id =>
    simp only [t_info_id, infoId]
    by_cases h : tvs ts xs = true
    · rw [if_pos ((tvs_iff _ _).2 h), if_pos h]
    · rw [if_neg (mt (tvs_iff _ _).1 h), if_neg h]

def addName (nm : Id) (id : Nat) (m : spt (List Id)) : spt (List Id) :=
  insC 100 id (nm :: (match lookC m id with | none => [] | some nms => nms)) m

theorem addName_eq (nm : Id) (id : Nat) (m : spt (List Id)) : add_type_name nm id m = addName nm id m := by
  unfold add_type_name addName
  rw [← insC_eq, lookC_eq]
  cases lookC m id <;> rfl

def idMap (ienv : inf_env) : spt (List Id) :=
  List.foldr (fun (p : Id × Option Nat) m => match p.2 with | none => m | some id => addName p.1 id m) LN
    (List.map (fun p => (p.1, infoId p.2)) (nsContents (inf_env.inf_t ienv)))

theorem update_eq (ienv : inf_env) :
    update_type_names ienv empty_type_names = { id_map := idMap ienv, pp_fixes := «namespace».nsEmpty } := by
  unfold update_type_names idMap empty_type_names
  simp only [infoId_eq, FOLDR, MAP, type_names.mk.injEq, and_true]
  congr 1
  funext p m
  obtain ⟨nm, o⟩ := p
  cases o <;> simp [addName_eq]

def curB (ienv : inf_env) (id : Nat) (nm : Id) : Bool :=
  match look (inf_env.inf_v ienv) (typeDecToPP.pp_prefix nm) with
  | none => false
  | some v =>
    match (strip_tapp_fun v.2).1.getLast? with
    | none => false
    | some (.Infer_Tvar_db _) => true
    | some (.Infer_Tapp _ id2) => decide (id2 = id)
    | some (.Infer_Tuvar _) => false

theorem LAST_eq {α : Type} [Nonempty α] (h : α) (l : List α) : (h :: l).getLast? = some (LAST (h :: l)) := by
  induction l generalizing h with
  | nil => simp [LAST]
  | cons a l ih => rw [LAST, List.getLast?_cons_cons]; exact ih a

theorem cur_eq (ienv : inf_env) (id : Nat) (nm : Id) : tn_current ienv id nm = (curB ienv id nm = true) := by
  unfold tn_current curB
  rw [look_eq]
  cases look (inf_env.inf_v ienv) (typeDecToPP.pp_prefix nm) with
  | none => simp
  | some v =>
    obtain ⟨n, ty⟩ := v
    simp only
    generalize strip_tapp_fun ty = q
    obtain ⟨ps, _⟩ := q
    cases ps with
    | nil => simp [NULL]
    | cons a l =>
      simp only [NULL, if_false, LAST_eq]
      cases LAST (a :: l) <;> simp

def fixOf (ienv : inf_env) (i : Nat) (ns : List Id) : List (Id × Option Id) :=
  let not_ok := ns.filter (fun n => !curB ienv i n)
  match not_ok with
  | [] => []
  | _ => not_ok.map (fun nm => (nm, ns.find? (curB ienv i)))

theorem notok_eq (ienv : inf_env) (i : Nat) (ns : List Id) :
    MAP Prod.fst (FILTER ((fun x => ¬x) ∘ Prod.snd) (MAP (fun n => (n, tn_current ienv i n)) ns)) =
      ns.filter (fun n => !curB ienv i n) := by
  induction ns with
  | nil => rfl
  | cons a l ih =>
    simp only [MAP, List.map_cons, FILTER, Function.comp, cur_eq] at ih ⊢
    by_cases h : curB ienv i a = true <;> simp [h] <;> simpa [Function.comp] using ih

theorem find_eq (ienv : inf_env) (i : Nat) (ns : List Id) (k : Nat) :
    OPTION_MAP Prod.fst (OPTION_MAP Prod.snd (INDEX_FIND k Prod.snd (MAP (fun n => (n, tn_current ienv i n)) ns))) =
      ns.find? (curB ienv i) := by
  induction ns generalizing k with
  | nil => rfl
  | cons a l ih =>
    simp only [MAP, List.map_cons, INDEX_FIND, cur_eq] at ih ⊢
    by_cases h : curB ienv i a = true
    · simp [h, OPTION_MAP]
    · simp only [if_neg h, List.find?_cons_of_neg h]
      exact ih _

def fixesC (ienv : inf_env) (m : spt (List Id)) : «namespace».namespace mlstring mlstring (Option Id) :=
  mkC (List.flatten (List.map (fun p => fixOf ienv p.1 p.2) (sortedC m)))

theorem FLAT_eq {α : Type} (l : List (List α)) : FLAT l = l.flatten := by
  induction l with
  | nil => rfl
  | cons h t ih => simp [FLAT, ih]

theorem init_eq (ienv : inf_env) (h : (fuelC 100 0 [(1, idMap ienv)] []).isSome = true) :
    init_type_names ienv = { id_map := idMap ienv, pp_fixes := fixesC ienv (idMap ienv) } := by
  unfold init_type_names tn_setup_fixes fixesC
  rw [update_eq]
  simp only [type_names.mk.injEq, true_and, mkC_eq, FLAT_eq, sorted_eq _ h]
  congr 2
  simp only [MAP, List.map_map]
  congr 1
  funext p
  obtain ⟨i, ns⟩ := p
  have h1 := notok_eq ienv i ns
  have h2 := find_eq ienv i ns 0
  simp only [MAP] at h1 h2
  simp only [Function.comp_apply, fixOf, FIND_SND]
  rw [← h1, ← h2]
  generalize FILTER ((fun x => ¬x) ∘ Prod.snd) (List.map (fun n => (n, tn_current ienv i n)) ns) = q
  cases q <;> simp [NULL, Function.comp_def]

end repl_init_types.Short

namespace repl_init_types
namespace Short
open HOL sptree addPrintVals
open ast (App Con Dlet Ident Lit NoLocs Opapp Pany StrLit dec exp locs op pat)
open infer (inf_env infertype_prog_inc init_config start_type_id)
open infer_t (Infer_Tapp Infer_Tvar_db infer_t)
open ml_monadBase (M_success exc)
open mlstring (implode mlstring)
open repl_moduleProg (repl_prog)
open typeSystem (Tapp Tvar t)

theorem repl_init_types_eq :
    repl_init_types =
      ({
          id_map :=
            BS
              (BS
                (BS
                  (BS
                    (BS LN [«namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "str_tree")))]
                      (LS [«namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "thunk_mode")))]))
                    [«namespace».Short (implode (lit "double")),
                      «namespace».Long (implode (lit "Double")) («namespace».Short (implode (lit "double")))]
                    (BS (LS [«namespace».Short (implode (lit "hol_type")), «namespace».Short (implode (lit "type"))])
                      [«namespace».Short (implode (lit "balanced_map"))]
                      (LS [«namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "lop")))])))
                  [«namespace».Short (implode (lit "list")),
                    «namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "list")))]
                  (BS
                    (BS LN [«namespace».Long (implode (lit "TextIO")) («namespace».Short (implode (lit "raw_instream")))]
                      (LS [«namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "div_round")))]))
                    [«namespace».Short (implode (lit "vector")),
                      «namespace».Long (implode (lit "Vector")) («namespace».Short (implode (lit "vector")))]
                    (BS (LS [«namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "shape_assert")))])
                      [«namespace».Short (implode (lit "app_list"))]
                      (LS [«namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "lit")))]))))
                [«namespace».Short (implode (lit "char")),
                  «namespace».Long (implode (lit "Char")) («namespace».Short (implode (lit "char")))]
                (BN
                  (BS
                    (BS LN [«namespace».Long (implode (lit "TextIO")) («namespace».Short (implode (lit "instream")))]
                      (LS [«namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "opb")))]))
                    [«namespace».Short (implode (lit "byte")), «namespace».Short (implode (lit "word8")),
                      «namespace».Long (implode (lit "Word8")) («namespace».Short (implode (lit "word")))]
                    (BS (LS [«namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "dec")))])
                      [«namespace».Long (implode (lit "PrettyPrinter"))
                          («namespace».Short (implode (lit "default_type")))]
                      (LS [«namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "ast_t")))])))
                  (BS
                    (BS (LS [«namespace».Short (implode (lit "thm"))])
                      [«namespace».Short (implode (lit "set")),
                        «namespace».Long (implode (lit "Set")) («namespace».Short (implode (lit "set")))]
                      (LS [«namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "word_size")))]))
                    [«namespace».Short (implode (lit "string")),
                      «namespace».Long (implode (lit "String")) («namespace».Short (implode (lit "string")))]
                    (BS (LS [«namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "op")))])
                      [«namespace».Short (implode (lit "ordering"))] LN))))
              [«namespace».Short (implode (lit "array")),
                «namespace».Long (implode (lit "Array")) («namespace».Short (implode (lit "array")))]
              (BS
                (BS
                  (BS
                    (BS LN [«namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "sexp")))]
                      (LS [«namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "test")))]))
                    [«namespace».Short (implode (lit "byte_array")), «namespace».Short (implode (lit "word8array"))]
                    (BS LN
                      [«namespace».Short (implode (lit "rat")),
                        «namespace».Long (implode (lit "Rat")) («namespace».Short (implode (lit "rat")))]
                      (LS [«namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "pat")))])))
                  [«namespace».Short (implode (lit "int")),
                    «namespace».Long (implode (lit "Int")) («namespace».Short (implode (lit "int")))]
                  (BS
                    (BS (LS [«namespace».Short (implode (lit "update"))])
                      [«namespace».Long (implode (lit "Hashtable")) («namespace».Short (implode (lit "hashtable")))]
                      (LS [«namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "prim_type")))]))
                    [«namespace».Short (implode (lit "unit")),
                      «namespace».Long (implode (lit "Runtime")) («namespace».Short (implode (lit "unit")))]
                    (BS (LS [«namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "locs")))])
                      [«namespace».Short (implode (lit "sum"))]
                      (LS [«namespace».Long (implode (lit "SocketIO")) («namespace».Short (implode (lit "socket")))]))))
                [«namespace».Short (implode (lit "bool"))]
                (BS
                  (BS
                    (BS LN [«namespace».Long (implode (lit "TextIO")) («namespace».Short (implode (lit "outstream")))]
                      (LS [«namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "arith")))]))
                    [«namespace».Short (implode (lit "word64")),
                      «namespace».Long (implode (lit "Word64")) («namespace».Short (implode (lit "word")))]
                    (BS (LS [«namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "exp")))])
                      [«namespace».Long (implode (lit "PrettyPrinter")) («namespace».Short (implode (lit "pp_data")))]
                      (LS [«namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "id")))])))
                  [«namespace».Short (implode (lit "exn"))]
                  (BS
                    (BS (LS [«namespace».Short (implode (lit "term"))])
                      [«namespace».Short (implode (lit "map")), «namespace».Short (implode (lit "map")),
                        «namespace».Long (implode (lit "Map")) («namespace».Short (implode (lit "map")))]
                      (LS [«namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "shift")))]))
                    [«namespace».Short (implode (lit "ref"))]
                    (BS (LS [«namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "thunk_op")))])
                      [«namespace».Short (implode (lit "option")),
                        «namespace».Long (implode (lit "Option")) («namespace».Short (implode (lit "option")))]
                      LN)))),
          pp_fixes :=
            «namespace».Bind
              [(implode (lit "byte"), some («namespace».Short (implode (lit "word8")))),
                (implode (lit "byte_array"), some («namespace».Short (implode (lit "word8array")))),
                (implode (lit "double"),
                  some («namespace».Long (implode (lit "Double")) («namespace».Short (implode (lit "double"))))),
                (implode (lit "rat"),
                  some («namespace».Long (implode (lit "Rat")) («namespace».Short (implode (lit "rat"))))),
                (implode (lit "balanced_map"), none), (implode (lit "map"), none), (implode (lit "map"), none),
                (implode (lit "set"), none)]
              [(implode (lit "Array"),
                  «namespace».Bind [(implode (lit "array"), some («namespace».Short (implode (lit "array"))))] []),
                (implode (lit "Char"),
                  «namespace».Bind [(implode (lit "char"), some («namespace».Short (implode (lit "char"))))] []),
                (implode (lit "Int"),
                  «namespace».Bind [(implode (lit "int"), some («namespace».Short (implode (lit "int"))))] []),
                (implode (lit "List"),
                  «namespace».Bind [(implode (lit "list"), some («namespace».Short (implode (lit "list"))))] []),
                (implode (lit "String"),
                  «namespace».Bind [(implode (lit "string"), some («namespace».Short (implode (lit "string"))))] []),
                (implode (lit "Runtime"),
                  «namespace».Bind [(implode (lit "unit"), some («namespace».Short (implode (lit "unit"))))] []),
                (implode (lit "Vector"),
                  «namespace».Bind [(implode (lit "vector"), some («namespace».Short (implode (lit "vector"))))] []),
                (implode (lit "Word64"),
                  «namespace».Bind [(implode (lit "word"), some («namespace».Short (implode (lit "word64"))))] []),
                (implode (lit "Word8"),
                  «namespace».Bind [(implode (lit "word"), some («namespace».Short (implode (lit "word8"))))] []),
                (implode (lit "Option"),
                  «namespace».Bind [(implode (lit "option"), some («namespace».Short (implode (lit "option"))))] []),
                (implode (lit "Map"), «namespace».Bind [(implode (lit "map"), none)] []),
                (implode (lit "Set"), «namespace».Bind [(implode (lit "set"), none)] []),
                (implode (lit "Hashtable"), «namespace».Bind [(implode (lit "hashtable"), none)] []),
                (implode (lit "TextIO"),
                  «namespace».Bind
                    [(implode (lit "raw_instream"), none), (implode (lit "outstream"), none),
                      (implode (lit "instream"), none)]
                    []),
                (implode (lit "TextIO"),
                  «namespace».Bind [(implode (lit "outstream"), none), (implode (lit "instream"), none)] []),
                (implode (lit "TextIO"), «namespace».Bind [(implode (lit "instream"), none)] []),
                (implode (lit "SocketIO"), «namespace».Bind [(implode (lit "socket"), none)] [])] :
          type_names },
        {
          inf_v :=
            «namespace».Bind
              [(implode (lit "pp_update"), 0, Infer_Tapp [Infer_Tapp [] 57, Infer_Tapp [] 19] 4),
                (implode (lit "pp_thm"), 0, Infer_Tapp [Infer_Tapp [] 56, Infer_Tapp [] 19] 4),
                (implode (lit "pp_term"), 0, Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [] 19] 4),
                (implode (lit "pp_hol_type"), 0, Infer_Tapp [Infer_Tapp [] 54, Infer_Tapp [] 19] 4),
                (implode (lit "pp_type"), 0, Infer_Tapp [Infer_Tapp [] 54, Infer_Tapp [] 19] 4),
                (implode (lit "print_pp"), 0, Infer_Tapp [Infer_Tapp [] 19, Infer_Tapp [] 9] 4),
                (implode (lit "print_int"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 9] 4),
                (implode (lit "print_app_list"), 0, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8] 18, Infer_Tapp [] 9] 4),
                (implode (lit "print"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 9] 4),
                (implode (lit "pp_app_list"), 1,
                  Infer_Tapp
                    [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4,
                      Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 18, Infer_Tapp [] 19] 4]
                    4),
                (implode (lit "pp_sum"), 2,
                  Infer_Tapp
                    [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4,
                      Infer_Tapp
                        [Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 19] 4,
                          Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 17, Infer_Tapp [] 19] 4]
                        4]
                    4),
                (implode (lit "pp_ordering"), 0, Infer_Tapp [Infer_Tapp [] 16, Infer_Tapp [] 19] 4),
                (implode (lit "pp_option"), 1,
                  Infer_Tapp
                    [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4,
                      Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 15, Infer_Tapp [] 19] 4]
                    4),
                (implode (lit "pp_word64"), 0, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 19] 4),
                (implode (lit "pp_word8"), 0, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 19] 4),
                (implode (lit "pp_int"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 19] 4),
                (implode (lit "pp_fun"), 0, Infer_Tapp [] 19),
                (implode (lit "pp_word8array"), 1, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4),
                (implode (lit "pp_array"), 2,
                  Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 19] 4] 4),
                (implode (lit "pp_ref"), 2,
                  Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 19] 4] 4),
                (implode (lit "pp_app_list"), 1,
                  Infer_Tapp
                    [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4,
                      Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 18, Infer_Tapp [] 19] 4]
                    4),
                (implode (lit "pp_string"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 19] 4),
                (implode (lit "pp_char"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 19] 4),
                (implode (lit "pp_bool"), 0, Infer_Tapp [Infer_Tapp [] 1, Infer_Tapp [] 19] 4),
                (implode (lit "pp_list"), 1,
                  Infer_Tapp
                    [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4,
                      Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [] 19] 4]
                    4),
                (implode (lit "pp_vector"), 1,
                  Infer_Tapp
                    [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4,
                      Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 10, Infer_Tapp [] 19] 4]
                    4),
                (implode (lit "pp_unit"), 1, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4),
                (implode (lit "pp_exn"), 1, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4),
                (implode (lit "!"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 7, Infer_Tvar_db 0] 4),
                (implode (lit ":="), 1,
                  Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 7, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 9] 4] 4),
                (implode (lit "compare"), 1,
                  Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 5] 4] 4),
                (implode (lit "^"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 8] 4] 4),
                (implode (lit "<>"), 1, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4] 4),
                (implode (lit "not"), 0, Infer_Tapp [Infer_Tapp [] 1, Infer_Tapp [] 1] 4),
                (implode (lit "="), 1, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4] 4),
                (implode (lit "@"), 1,
                  Infer_Tapp
                    [Infer_Tapp [Infer_Tvar_db 0] 6,
                      Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                    4),
                (implode (lit "~"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4),
                (implode (lit ">="), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4] 4),
                (implode (lit "<="), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4] 4),
                (implode (lit ">"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4] 4),
                (implode (lit "<"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4] 4),
                (implode (lit "mod"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
                (implode (lit "div"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
                (implode (lit "*"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
                (implode (lit "-"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
                (implode (lit "+"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
                (implode (lit "repeat"), 2,
                  Infer_Tapp
                    [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4] 4),
                (implode (lit "append"), 1,
                  Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 18, Infer_Tapp [Infer_Tvar_db 0] 6] 4),
                (implode (lit "least"), 0,
                  Infer_Tapp [Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4, Infer_Tapp [] 5] 4),
                (implode (lit "owhile"), 1,
                  Infer_Tapp
                    [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                      Infer_Tapp
                        [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4,
                          Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0] 15] 4]
                        4]
                    4),
                (implode (lit "while"), 1,
                  Infer_Tapp
                    [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                      Infer_Tapp
                        [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4]
                        4]
                    4),
                (implode (lit "pre"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4),
                (implode (lit "abs_diff"), 0,
                  Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
                (implode (lit "funpow"), 1,
                  Infer_Tapp
                    [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4,
                      Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4] 4]
                    4),
                (implode (lit "odd"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4),
                (implode (lit "even"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4),
                (implode (lit "max"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
                (implode (lit "min"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
                (implode (lit "exp"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
                (implode (lit "exp"), 0,
                  Infer_Tapp
                    [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4] 4),
                (implode (lit "update"), 2,
                  Infer_Tapp
                    [Infer_Tvar_db 0,
                      Infer_Tapp
                        [Infer_Tvar_db 1,
                          Infer_Tapp
                            [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                              Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4]
                            4]
                        4]
                    4),
                (implode (lit "const"), 2,
                  Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 0] 4] 4),
                (implode (lit "flip"), 3,
                  Infer_Tapp
                    [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 2] 4] 4,
                      Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 2] 4] 4]
                    4),
                (implode (lit "id"), 1, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4),
                (implode (lit "o"), 3,
                  Infer_Tapp
                    [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                      Infer_Tapp
                        [Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 0] 4, Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 1] 4]
                        4]
                    4),
                (implode (lit "uncurry"), 3,
                  Infer_Tapp
                    [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 2] 4] 4,
                      Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9, Infer_Tvar_db 2] 4]
                    4),
                (implode (lit "curry"), 3,
                  Infer_Tapp
                    [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9, Infer_Tvar_db 2] 4,
                      Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 2] 4] 4]
                    4),
                (implode (lit "snd"), 2, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9, Infer_Tvar_db 1] 4),
                (implode (lit "fst"), 2, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9, Infer_Tvar_db 0] 4)]
              [(implode (lit "Repl"),
                  «namespace».Bind
                    [(implode (lit "readNextString"), 0, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 9, Infer_Tapp [] 9] 4] 7),
                      (implode (lit "charsFrom"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 2] 6] 4),
                      (implode (lit "errorMessage"), 0, Infer_Tapp [Infer_Tapp [] 8] 7),
                      (implode (lit "nextInput"), 0,
                        Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 52] 6] 17] 7),
                      (implode (lit "isEOF"), 0, Infer_Tapp [Infer_Tapp [] 1] 7),
                      (implode (lit "exn"), 0, Infer_Tapp [Infer_Tapp [] 3] 7)]
                    []),
                (implode (lit "Interrupt"),
                  «namespace».Bind
                    [(implode (lit "poll"), 0, Infer_Tapp [Infer_Tapp [] 9, Infer_Tapp [] 9] 4),
                      (implode (lit "check"), 0, Infer_Tapp [Infer_Tapp [] 9, Infer_Tapp [] 9] 4),
                      (implode (lit "freq"), 0, Infer_Tapp [Infer_Tapp [] 5] 7)]
                    []),
                (implode (lit "Kernel"),
                  «namespace».Bind
                    [(implode (lit "compute"), 0,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [Infer_Tapp [] 56] 6, Infer_Tapp [Infer_Tapp [] 56] 6] 9,
                            Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [] 56] 4]
                          4),
                      (implode (lit "compute_add"), 0,
                        Infer_Tapp [Infer_Tapp [Infer_Tapp [] 56] 6, Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [] 56] 4]
                          4),
                      (implode (lit "print_thm"), 0, Infer_Tapp [Infer_Tapp [] 56, Infer_Tapp [] 9] 4),
                      (implode (lit "constants"), 0,
                        Infer_Tapp [Infer_Tapp [] 9, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 54] 9] 6] 4),
                      (implode (lit "types"), 0,
                        Infer_Tapp [Infer_Tapp [] 9, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 5] 9] 6] 4),
                      (implode (lit "axioms"), 0, Infer_Tapp [Infer_Tapp [] 9, Infer_Tapp [Infer_Tapp [] 56] 6] 4),
                      (implode (lit "new_basic_type_definition"), 0,
                        Infer_Tapp
                          [Infer_Tapp
                              [Infer_Tapp [] 8,
                                Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 56] 9] 9]
                              9,
                            Infer_Tapp [Infer_Tapp [] 56, Infer_Tapp [] 56] 9]
                          4),
                      (implode (lit "INST"), 0,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [] 55] 9] 6,
                            Infer_Tapp [Infer_Tapp [] 56, Infer_Tapp [] 56] 4]
                          4),
                      (implode (lit "INST_TYPE"), 0,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [Infer_Tapp [] 54, Infer_Tapp [] 54] 9] 6,
                            Infer_Tapp [Infer_Tapp [] 56, Infer_Tapp [] 56] 4]
                          4),
                      (implode (lit "new_basic_definition"), 0, Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [] 56] 4),
                      (implode (lit "new_specification"), 0, Infer_Tapp [Infer_Tapp [] 56, Infer_Tapp [] 56] 4),
                      (implode (lit "DEDUCT_ANTISYM_RULE"), 0,
                        Infer_Tapp [Infer_Tapp [] 56, Infer_Tapp [Infer_Tapp [] 56, Infer_Tapp [] 56] 4] 4),
                      (implode (lit "BETA"), 0, Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [] 56] 4),
                      (implode (lit "ABS"), 0,
                        Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [Infer_Tapp [] 56, Infer_Tapp [] 56] 4] 4),
                      (implode (lit "MK_COMB"), 0,
                        Infer_Tapp [Infer_Tapp [Infer_Tapp [] 56, Infer_Tapp [] 56] 9, Infer_Tapp [] 56] 4),
                      (implode (lit "TRANS"), 0,
                        Infer_Tapp [Infer_Tapp [] 56, Infer_Tapp [Infer_Tapp [] 56, Infer_Tapp [] 56] 4] 4),
                      (implode (lit "REFL"), 0, Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [] 56] 4),
                      (implode (lit "inst"), 0,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [Infer_Tapp [] 54, Infer_Tapp [] 54] 9] 6,
                            Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [] 55] 4]
                          4),
                      (implode (lit "vsubst"), 0,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [] 55] 9] 6,
                            Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [] 55] 4]
                          4),
                      (implode (lit "new_axiom"), 0, Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [] 56] 4),
                      (implode (lit "ASSUME"), 0, Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [] 56] 4),
                      (implode (lit "EQ_MP"), 0,
                        Infer_Tapp [Infer_Tapp [] 56, Infer_Tapp [Infer_Tapp [] 56, Infer_Tapp [] 56] 4] 4),
                      (implode (lit "new_type"), 0,
                        Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 5] 9, Infer_Tapp [] 9] 4),
                      (implode (lit "new_constant"), 0,
                        Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 54] 9, Infer_Tapp [] 9] 4),
                      (implode (lit "mk_const"), 0,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 54, Infer_Tapp [] 54] 9] 6]
                              9,
                            Infer_Tapp [] 55]
                          4),
                      (implode (lit "mk_comb"), 0,
                        Infer_Tapp [Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [] 55] 9, Infer_Tapp [] 55] 4),
                      (implode (lit "get_const_type"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 54] 4),
                      (implode (lit "call_type_of"), 0, Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [] 54] 4),
                      (implode (lit "mk_type"), 0,
                        Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 54] 6] 9, Infer_Tapp [] 54] 4),
                      (implode (lit "get_type_arity"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 5] 4),
                      (implode (lit "mk_abs"), 0,
                        Infer_Tapp [Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [] 55] 9, Infer_Tapp [] 55] 4),
                      (implode (lit "dest_eq"), 0,
                        Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [] 55] 9] 4),
                      (implode (lit "rand"), 0, Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [] 55] 4),
                      (implode (lit "rator"), 0, Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [] 55] 4),
                      (implode (lit "dest_abs"), 0,
                        Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [] 55] 9] 4),
                      (implode (lit "dest_comb"), 0,
                        Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [] 55] 9] 4),
                      (implode (lit "dest_const"), 0,
                        Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 54] 9] 4),
                      (implode (lit "dest_var"), 0,
                        Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 54] 9] 4),
                      (implode (lit "dest_vartype"), 0, Infer_Tapp [Infer_Tapp [] 54, Infer_Tapp [] 8] 4),
                      (implode (lit "dest_type"), 0,
                        Infer_Tapp [Infer_Tapp [] 54, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 54] 6] 9] 4),
                      (implode (lit "concl"), 0, Infer_Tapp [Infer_Tapp [] 56, Infer_Tapp [] 55] 4),
                      (implode (lit "hyp"), 0, Infer_Tapp [Infer_Tapp [] 56, Infer_Tapp [Infer_Tapp [] 55] 6] 4),
                      (implode (lit "dest_thm"), 0,
                        Infer_Tapp [Infer_Tapp [] 56, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 55] 6, Infer_Tapp [] 55] 9]
                          4),
                      (implode (lit "call_variant"), 0,
                        Infer_Tapp [Infer_Tapp [Infer_Tapp [] 55] 6, Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [] 55] 4]
                          4),
                      (implode (lit "call_type_vars_in_term"), 0,
                        Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [Infer_Tapp [] 8] 6] 4),
                      (implode (lit "call_tyvars"), 0, Infer_Tapp [Infer_Tapp [] 54, Infer_Tapp [Infer_Tapp [] 8] 6] 4),
                      (implode (lit "freesl"), 0,
                        Infer_Tapp [Infer_Tapp [Infer_Tapp [] 55] 6, Infer_Tapp [Infer_Tapp [] 55] 6] 4),
                      (implode (lit "call_frees"), 0, Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [Infer_Tapp [] 55] 6] 4),
                      (implode (lit "call_freesin"), 0,
                        Infer_Tapp [Infer_Tapp [Infer_Tapp [] 55] 6, Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [] 1] 4] 4),
                      (implode (lit "call_vfree_in"), 0,
                        Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [] 1] 4] 4),
                      (implode (lit "mk_var"), 0,
                        Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 54] 9, Infer_Tapp [] 55] 4),
                      (implode (lit "is_comb"), 0, Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [] 1] 4),
                      (implode (lit "is_abs"), 0, Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [] 1] 4),
                      (implode (lit "is_const"), 0, Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [] 1] 4),
                      (implode (lit "is_var"), 0, Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [] 1] 4),
                      (implode (lit "type_subst"), 0,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [Infer_Tapp [] 54, Infer_Tapp [] 54] 9] 6,
                            Infer_Tapp [Infer_Tapp [] 54, Infer_Tapp [] 54] 4]
                          4),
                      (implode (lit "is_vartype"), 0, Infer_Tapp [Infer_Tapp [] 54, Infer_Tapp [] 1] 4),
                      (implode (lit "is_type"), 0, Infer_Tapp [Infer_Tapp [] 54, Infer_Tapp [] 1] 4),
                      (implode (lit "mk_vartype"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 54] 4)]
                    []),
                (implode (lit "AstSexp"),
                  «namespace».Bind
                    [(implode (lit "to_dec_list"), 0,
                        Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 52] 6] 15] 4),
                      (implode (lit "to_dec"), 0, Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [Infer_Tapp [] 52] 15] 4),
                      (implode (lit "to_decs"), 0,
                        Infer_Tapp [Infer_Tapp [Infer_Tapp [] 29] 6, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 52] 6] 15] 4),
                      (implode (lit "to_type_def"), 0,
                        Infer_Tapp
                          [Infer_Tapp [] 29,
                            Infer_Tapp
                              [Infer_Tapp
                                  [Infer_Tapp
                                      [Infer_Tapp [Infer_Tapp [] 8] 6,
                                        Infer_Tapp
                                          [Infer_Tapp [] 8,
                                            Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 36] 6] 9]
                                              6]
                                          9]
                                      9]
                                  6]
                              15]
                          4),
                      (implode (lit "to_tdef"), 0,
                        Infer_Tapp
                          [Infer_Tapp [] 29,
                            Infer_Tapp
                              [Infer_Tapp
                                  [Infer_Tapp [Infer_Tapp [] 8] 6,
                                    Infer_Tapp
                                      [Infer_Tapp [] 8,
                                        Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 36] 6] 9] 6]
                                      9]
                                  9]
                              15]
                          4),
                      (implode (lit "to_ctor"), 0,
                        Infer_Tapp
                          [Infer_Tapp [] 29,
                            Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 36] 6] 9] 15]
                          4),
                      (implode (lit "to_exp"), 0, Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [Infer_Tapp [] 51] 15] 4),
                      (implode (lit "to_exps"), 0,
                        Infer_Tapp [Infer_Tapp [Infer_Tapp [] 29] 6, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 51] 6] 15] 4),
                      (implode (lit "to_pes"), 0,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [] 29] 6,
                            Infer_Tapp [Infer_Tapp [Infer_Tapp [Infer_Tapp [] 37, Infer_Tapp [] 51] 9] 6] 15]
                          4),
                      (implode (lit "to_funs"), 0,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [] 29] 6,
                            Infer_Tapp
                              [Infer_Tapp
                                  [Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 51] 9] 9] 6]
                              15]
                          4),
                      (implode (lit "opt_mmap"), 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1] 15] 4,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 1] 6] 15] 4]
                          4),
                      (implode (lit "to_shape"), 0, Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [Infer_Tapp [] 50] 15] 4),
                      (implode (lit "to_shapes"), 0,
                        Infer_Tapp [Infer_Tapp [Infer_Tapp [] 29] 6, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 50] 6] 15] 4),
                      (implode (lit "to_locs"), 0, Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [Infer_Tapp [] 49] 15] 4),
                      (implode (lit "to_lop"), 0, Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [Infer_Tapp [] 38] 15] 4),
                      (implode (lit "to_pat"), 0, Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [Infer_Tapp [] 37] 15] 4),
                      (implode (lit "to_pats"), 0,
                        Infer_Tapp [Infer_Tapp [Infer_Tapp [] 29] 6, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 37] 6] 15] 4),
                      (implode (lit "to_ast_t"), 0, Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [Infer_Tapp [] 36] 15] 4),
                      (implode (lit "to_ast_ts"), 0,
                        Infer_Tapp [Infer_Tapp [Infer_Tapp [] 29] 6, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 36] 6] 15] 4),
                      (implode (lit "to_op"), 0, Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [Infer_Tapp [] 48] 15] 4),
                      (implode (lit "to_prim_type"), 0,
                        Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [Infer_Tapp [] 41] 15] 4),
                      (implode (lit "to_test"), 0, Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [Infer_Tapp [] 45] 15] 4),
                      (implode (lit "to_opb"), 0, Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [Infer_Tapp [] 44] 15] 4),
                      (implode (lit "to_thunk_op"), 0, Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [Infer_Tapp [] 47] 15] 4),
                      (implode (lit "to_thunk_mode"), 0,
                        Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [Infer_Tapp [] 46] 15] 4),
                      (implode (lit "to_word_size"), 0,
                        Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [Infer_Tapp [] 40] 15] 4),
                      (implode (lit "to_arith"), 0, Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [Infer_Tapp [] 43] 15] 4),
                      (implode (lit "to_div_round"), 0,
                        Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [Infer_Tapp [] 42] 15] 4),
                      (implode (lit "to_shift"), 0, Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [Infer_Tapp [] 39] 15] 4),
                      (implode (lit "to_lit"), 0, Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [Infer_Tapp [] 34] 15] 4),
                      (implode (lit "to_id"), 0,
                        Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 8] 35] 15]
                          4),
                      (implode (lit "to_option"), 1,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [Infer_Tvar_db 0] 15] 4,
                            Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 15] 15] 4]
                          4),
                      (implode (lit "dest_tagged"), 0,
                        Infer_Tapp
                          [Infer_Tapp [] 29,
                            Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 29] 6] 9] 15]
                          4),
                      (implode (lit "to_int_pair"), 0,
                        Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 9] 15] 4),
                      (implode (lit "dest_expr"), 0,
                        Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 29] 6] 15] 4),
                      (implode (lit "dest_atom"), 0, Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [Infer_Tapp [] 8] 15] 4),
                      (implode (lit "from_dec_list"), 0,
                        Infer_Tapp [Infer_Tapp [Infer_Tapp [] 52] 6, Infer_Tapp [] 29] 4),
                      (implode (lit "from_dec"), 0, Infer_Tapp [Infer_Tapp [] 52, Infer_Tapp [] 29] 4),
                      (implode (lit "from_decs"), 0,
                        Infer_Tapp [Infer_Tapp [Infer_Tapp [] 52] 6, Infer_Tapp [Infer_Tapp [] 29] 6] 4),
                      (implode (lit "from_type_def"), 0,
                        Infer_Tapp
                          [Infer_Tapp
                              [Infer_Tapp
                                  [Infer_Tapp [Infer_Tapp [] 8] 6,
                                    Infer_Tapp
                                      [Infer_Tapp [] 8,
                                        Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 36] 6] 9] 6]
                                      9]
                                  9]
                              6,
                            Infer_Tapp [] 29]
                          4),
                      (implode (lit "from_tdef"), 0,
                        Infer_Tapp
                          [Infer_Tapp
                              [Infer_Tapp [Infer_Tapp [] 8] 6,
                                Infer_Tapp
                                  [Infer_Tapp [] 8,
                                    Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 36] 6] 9] 6]
                                  9]
                              9,
                            Infer_Tapp [] 29]
                          4),
                      (implode (lit "from_ctor"), 0,
                        Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 36] 6] 9, Infer_Tapp [] 29] 4),
                      (implode (lit "from_exp"), 0, Infer_Tapp [Infer_Tapp [] 51, Infer_Tapp [] 29] 4),
                      (implode (lit "from_exps"), 0,
                        Infer_Tapp [Infer_Tapp [Infer_Tapp [] 51] 6, Infer_Tapp [Infer_Tapp [] 29] 6] 4),
                      (implode (lit "from_pes"), 0,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [Infer_Tapp [] 37, Infer_Tapp [] 51] 9] 6,
                            Infer_Tapp [Infer_Tapp [] 29] 6]
                          4),
                      (implode (lit "from_funs"), 0,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 51] 9] 9]
                              6,
                            Infer_Tapp [Infer_Tapp [] 29] 6]
                          4),
                      (implode (lit "from_shape"), 0, Infer_Tapp [Infer_Tapp [] 50, Infer_Tapp [] 29] 4),
                      (implode (lit "from_shapes"), 0,
                        Infer_Tapp [Infer_Tapp [Infer_Tapp [] 50] 6, Infer_Tapp [Infer_Tapp [] 29] 6] 4),
                      (implode (lit "from_locs"), 0, Infer_Tapp [Infer_Tapp [] 49, Infer_Tapp [] 29] 4),
                      (implode (lit "from_lop"), 0, Infer_Tapp [Infer_Tapp [] 38, Infer_Tapp [] 29] 4),
                      (implode (lit "from_pat"), 0, Infer_Tapp [Infer_Tapp [] 37, Infer_Tapp [] 29] 4),
                      (implode (lit "from_pats"), 0,
                        Infer_Tapp [Infer_Tapp [Infer_Tapp [] 37] 6, Infer_Tapp [Infer_Tapp [] 29] 6] 4),
                      (implode (lit "from_ast_t"), 0, Infer_Tapp [Infer_Tapp [] 36, Infer_Tapp [] 29] 4),
                      (implode (lit "from_ast_ts"), 0,
                        Infer_Tapp [Infer_Tapp [Infer_Tapp [] 36] 6, Infer_Tapp [Infer_Tapp [] 29] 6] 4),
                      (implode (lit "from_op"), 0, Infer_Tapp [Infer_Tapp [] 48, Infer_Tapp [] 29] 4),
                      (implode (lit "from_prim_type"), 0, Infer_Tapp [Infer_Tapp [] 41, Infer_Tapp [] 29] 4),
                      (implode (lit "from_test"), 0, Infer_Tapp [Infer_Tapp [] 45, Infer_Tapp [] 29] 4),
                      (implode (lit "from_opb"), 0, Infer_Tapp [Infer_Tapp [] 44, Infer_Tapp [] 29] 4),
                      (implode (lit "from_thunk_op"), 0, Infer_Tapp [Infer_Tapp [] 47, Infer_Tapp [] 29] 4),
                      (implode (lit "from_thunk_mode"), 0, Infer_Tapp [Infer_Tapp [] 46, Infer_Tapp [] 29] 4),
                      (implode (lit "from_word_size"), 0, Infer_Tapp [Infer_Tapp [] 40, Infer_Tapp [] 29] 4),
                      (implode (lit "from_arith"), 0, Infer_Tapp [Infer_Tapp [] 43, Infer_Tapp [] 29] 4),
                      (implode (lit "from_div_round"), 0, Infer_Tapp [Infer_Tapp [] 42, Infer_Tapp [] 29] 4),
                      (implode (lit "from_shift"), 0, Infer_Tapp [Infer_Tapp [] 39, Infer_Tapp [] 29] 4),
                      (implode (lit "from_lit"), 0, Infer_Tapp [Infer_Tapp [] 34, Infer_Tapp [] 29] 4),
                      (implode (lit "from_id"), 0,
                        Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 8] 35, Infer_Tapp [] 29] 4),
                      (implode (lit "from_int_pair"), 0,
                        Infer_Tapp [Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 9, Infer_Tapp [] 29] 4),
                      (implode (lit "from_option"), 1,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 29] 4,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 15, Infer_Tapp [] 29] 4]
                          4)]
                    []),
                (implode (lit "Ast"),
                  «namespace».Bind
                    [(implode (lit "pp_dec"), 0, Infer_Tapp [Infer_Tapp [] 52, Infer_Tapp [] 19] 4),
                      (implode (lit "pp_exp"), 0, Infer_Tapp [Infer_Tapp [] 51, Infer_Tapp [] 19] 4),
                      (implode (lit "pp_shape_assert"), 0, Infer_Tapp [Infer_Tapp [] 50, Infer_Tapp [] 19] 4),
                      (implode (lit "pp_locs"), 0, Infer_Tapp [Infer_Tapp [] 49, Infer_Tapp [] 19] 4),
                      (implode (lit "pp_op"), 0, Infer_Tapp [Infer_Tapp [] 48, Infer_Tapp [] 19] 4),
                      (implode (lit "pp_thunk_op"), 0, Infer_Tapp [Infer_Tapp [] 47, Infer_Tapp [] 19] 4),
                      (implode (lit "pp_thunk_mode"), 0, Infer_Tapp [Infer_Tapp [] 46, Infer_Tapp [] 19] 4),
                      (implode (lit "pp_test"), 0, Infer_Tapp [Infer_Tapp [] 45, Infer_Tapp [] 19] 4),
                      (implode (lit "pp_opb"), 0, Infer_Tapp [Infer_Tapp [] 44, Infer_Tapp [] 19] 4),
                      (implode (lit "pp_arith"), 0, Infer_Tapp [Infer_Tapp [] 43, Infer_Tapp [] 19] 4),
                      (implode (lit "pp_div_round"), 0, Infer_Tapp [Infer_Tapp [] 42, Infer_Tapp [] 19] 4),
                      (implode (lit "pp_prim_type"), 0, Infer_Tapp [Infer_Tapp [] 41, Infer_Tapp [] 19] 4),
                      (implode (lit "pp_word_size"), 0, Infer_Tapp [Infer_Tapp [] 40, Infer_Tapp [] 19] 4),
                      (implode (lit "pp_shift"), 0, Infer_Tapp [Infer_Tapp [] 39, Infer_Tapp [] 19] 4),
                      (implode (lit "pp_lop"), 0, Infer_Tapp [Infer_Tapp [] 38, Infer_Tapp [] 19] 4),
                      (implode (lit "pp_pat"), 0, Infer_Tapp [Infer_Tapp [] 37, Infer_Tapp [] 19] 4),
                      (implode (lit "pp_ast_t"), 0, Infer_Tapp [Infer_Tapp [] 36, Infer_Tapp [] 19] 4),
                      (implode (lit "pp_id"), 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 19] 4,
                                Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 35, Infer_Tapp [] 19] 4]
                              4]
                          4),
                      (implode (lit "pp_lit"), 0, Infer_Tapp [Infer_Tapp [] 34, Infer_Tapp [] 19] 4)]
                    []),
                (implode (lit "SocketIO"),
                  «namespace».Bind
                    [(implode (lit "poll"), 0,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [] 5] 9] 6,
                            Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 5] 6] 15] 4]
                          4),
                      (implode (lit "pollNval"), 0, Infer_Tapp [] 5), (implode (lit "pollHup"), 0, Infer_Tapp [] 5),
                      (implode (lit "pollErr"), 0, Infer_Tapp [] 5), (implode (lit "pollOut"), 0, Infer_Tapp [] 5),
                      (implode (lit "pollIn"), 0, Infer_Tapp [] 5),
                      (implode (lit "setSendBufferSize"), 0,
                        Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
                      (implode (lit "setRecvBufferSize"), 0,
                        Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
                      (implode (lit "rawSendTo"), 0,
                        Infer_Tapp
                          [Infer_Tapp [] 33,
                            Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 9] 4] 4]
                          4),
                      (implode (lit "rawSend"), 0,
                        Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 9] 4] 4),
                      (implode (lit "rawRecv"), 0,
                        Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 8] 15] 4] 4),
                      (implode (lit "rawBind"), 0,
                        Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 9] 4] 4),
                      (implode (lit "ifMtu"), 0,
                        Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 5] 4] 4),
                      (implode (lit "ifIndex"), 0,
                        Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 5] 4] 4),
                      (implode (lit "rawSocket"), 0, Infer_Tapp [Infer_Tapp [] 9, Infer_Tapp [] 33] 4),
                      (implode (lit "rawSocketSetBufferSize"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 33] 4),
                      (implode (lit "close"), 0, Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [] 9] 4),
                      (implode (lit "send"), 0,
                        Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 9] 4] 4),
                      (implode (lit "recv"), 0,
                        Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 8] 4] 4),
                      (implode (lit "accept"), 0, Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [] 33] 4),
                      (implode (lit "listen"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 33] 4),
                      (implode (lit "listenSetBufferSize"), 0,
                        Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 33] 4] 4)]
                    []),
                (implode (lit "Sexp"),
                  «namespace».Bind
                    [(implode (lit "toPrettyString"), 0, Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [] 8] 4),
                      (implode (lit "toString"), 0, Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [] 8] 4),
                      (implode (lit "str_tree_to_strings"), 0,
                        Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 30, Infer_Tapp [Infer_Tapp [] 8] 6] 4] 4),
                      (implode (lit "inputSexp"), 0, Infer_Tapp [Infer_Tapp [] 28, Infer_Tapp [] 29] 4),
                      (implode (lit "fromString"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 29] 15] 4),
                      (implode (lit "parse"), 0,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [] 2] 6,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 2] 6] 9,
                                Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [Infer_Tapp [] 2] 6] 9]
                              17]
                          4),
                      (implode (lit "pp_str_tree"), 0, Infer_Tapp [Infer_Tapp [] 30, Infer_Tapp [] 19] 4),
                      (implode (lit "pp_sexp"), 0, Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [] 19] 4)]
                    []),
                (implode (lit "TextIO"),
                  «namespace».Bind
                    [(implode (lit "foldTokens"), 2,
                        Infer_Tapp
                          [Infer_Tapp [] 2,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4,
                                Infer_Tapp
                                  [Infer_Tapp [Infer_Tapp [] 8, Infer_Tvar_db 0] 4,
                                    Infer_Tapp
                                      [Infer_Tapp
                                          [Infer_Tapp [Infer_Tvar_db 0] 6,
                                            Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4]
                                          4,
                                        Infer_Tapp
                                          [Infer_Tvar_db 1,
                                            Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8] 15, Infer_Tapp [Infer_Tvar_db 1] 15]
                                              4]
                                          4]
                                      4]
                                  4]
                              4]
                          4),
                      (implode (lit "foldLines"), 1,
                        Infer_Tapp
                          [Infer_Tapp [] 2,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4] 4,
                                Infer_Tapp
                                  [Infer_Tvar_db 0,
                                    Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8] 15, Infer_Tapp [Infer_Tvar_db 0] 15] 4]
                                  4]
                              4]
                          4),
                      (implode (lit "foldChars"), 1,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4] 4,
                            Infer_Tapp
                              [Infer_Tvar_db 0,
                                Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8] 15, Infer_Tapp [Infer_Tvar_db 0] 15] 4]
                              4]
                          4),
                      (implode (lit "inputAllTokensFrom"), 1,
                        Infer_Tapp
                          [Infer_Tapp [] 2,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tapp [] 8] 15,
                                Infer_Tapp
                                  [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4,
                                    Infer_Tapp
                                      [Infer_Tapp [Infer_Tapp [] 8, Infer_Tvar_db 0] 4,
                                        Infer_Tapp [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6] 6] 15]
                                      4]
                                  4]
                              4]
                          4),
                      (implode (lit "inputAllTokensFile"), 1,
                        Infer_Tapp
                          [Infer_Tapp [] 2,
                            Infer_Tapp
                              [Infer_Tapp [] 8,
                                Infer_Tapp
                                  [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4,
                                    Infer_Tapp
                                      [Infer_Tapp [Infer_Tapp [] 8, Infer_Tvar_db 0] 4,
                                        Infer_Tapp [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6] 6] 15]
                                      4]
                                  4]
                              4]
                          4),
                      (implode (lit "inputAllTokens"), 1,
                        Infer_Tapp
                          [Infer_Tapp [] 2,
                            Infer_Tapp
                              [Infer_Tapp [] 28,
                                Infer_Tapp
                                  [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4,
                                    Infer_Tapp
                                      [Infer_Tapp [Infer_Tapp [] 8, Infer_Tvar_db 0] 4,
                                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6] 6]
                                      4]
                                  4]
                              4]
                          4),
                      (implode (lit "inputAllFrom"), 0,
                        Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8] 15, Infer_Tapp [Infer_Tapp [] 8] 15] 4),
                      (implode (lit "inputAll"), 0, Infer_Tapp [Infer_Tapp [] 28, Infer_Tapp [] 8] 4),
                      (implode (lit "inputLinesStdIn"), 0,
                        Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 8] 6] 4),
                      (implode (lit "inputLinesFile"), 0,
                        Infer_Tapp
                          [Infer_Tapp [] 2,
                            Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8] 6] 15] 4]
                          4),
                      (implode (lit "inputLines"), 0,
                        Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 28, Infer_Tapp [Infer_Tapp [] 8] 6] 4] 4),
                      (implode (lit "inputLineTokens"), 1,
                        Infer_Tapp
                          [Infer_Tapp [] 2,
                            Infer_Tapp
                              [Infer_Tapp [] 28,
                                Infer_Tapp
                                  [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4,
                                    Infer_Tapp
                                      [Infer_Tapp [Infer_Tapp [] 8, Infer_Tvar_db 0] 4,
                                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6] 15]
                                      4]
                                  4]
                              4]
                          4),
                      (implode (lit "inputLine"), 0, Infer_Tapp [Infer_Tapp [] 28, Infer_Tapp [Infer_Tapp [] 8] 15] 4),
                      (implode (lit "inputLineWith"), 0,
                        Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 28, Infer_Tapp [Infer_Tapp [] 8] 15] 4] 4),
                      (implode (lit "input1"), 0, Infer_Tapp [Infer_Tapp [] 28, Infer_Tapp [Infer_Tapp [] 2] 15] 4),
                      (implode (lit "peekChar"), 0, Infer_Tapp [Infer_Tapp [] 28, Infer_Tapp [Infer_Tapp [] 2] 15] 4),
                      (implode (lit "input"), 0,
                        Infer_Tapp
                          [Infer_Tapp [] 28,
                            Infer_Tapp
                              [Infer_Tapp [] 13,
                                Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4]
                              4]
                          4),
                      (implode (lit "closeIn"), 0, Infer_Tapp [Infer_Tapp [] 28, Infer_Tapp [] 9] 4),
                      (implode (lit "openIn"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 28] 4),
                      (implode (lit "openInSetBufferSize"), 0,
                        Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 28] 4] 4),
                      (implode (lit "openStdIn"), 0, Infer_Tapp [Infer_Tapp [] 9, Infer_Tapp [] 28] 4),
                      (implode (lit "openStdInSetBufferSize"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 28] 4),
                      (implode (lit "outputFile"), 0,
                        Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 9] 4] 4),
                      (implode (lit "closeOut"), 0, Infer_Tapp [Infer_Tapp [] 27, Infer_Tapp [] 9] 4),
                      (implode (lit "openOut"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 27] 4),
                      (implode (lit "print_list"), 0, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8] 6, Infer_Tapp [] 9] 4),
                      (implode (lit "print_err"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 9] 4),
                      (implode (lit "print"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 9] 4),
                      (implode (lit "output"), 0,
                        Infer_Tapp [Infer_Tapp [] 27, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 9] 4] 4),
                      (implode (lit "output1"), 0,
                        Infer_Tapp [Infer_Tapp [] 27, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 9] 4] 4),
                      (implode (lit "stdErr"), 0, Infer_Tapp [] 27), (implode (lit "stdOut"), 0, Infer_Tapp [] 27)]
                    []),
                (implode (lit "Marshalling"),
                  «namespace».Bind
                    [(implode (lit "w22n"), 0,
                        Infer_Tapp [Infer_Tapp [] 13, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
                      (implode (lit "n2w2"), 0,
                        Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp [Infer_Tapp [] 13, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 9] 4] 4]
                          4)]
                    []),
                (implode (lit "Double"),
                  «namespace».Bind
                    [(implode (lit "pp_double"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 19] 4),
                      (implode (lit "poszero64"), 0, Infer_Tapp [] 14), (implode (lit "posmin64"), 0, Infer_Tapp [] 14),
                      (implode (lit "neginf64"), 0, Infer_Tapp [] 14), (implode (lit "posinf64"), 0, Infer_Tapp [] 14),
                      (implode (lit "ffloat_ulp"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4),
                      (implode (lit "twicemaxulp"), 0, Infer_Tapp [] 14), (implode (lit "maxulp"), 0, Infer_Tapp [] 14),
                      (implode (lit "flt_max"), 0, Infer_Tapp [] 14),
                      (implode (lit "float_is_zero"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 1] 4),
                      (implode (lit "float_is_finite"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 1] 4),
                      (implode (lit "fnext_lo"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4),
                      (implode (lit "fnext_hi"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4),
                      (implode (lit "construct"), 0,
                        Infer_Tapp
                          [Infer_Tapp [] 11,
                            Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 14] 4] 4]
                          4),
                      (implode (lit "sign"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 11] 4),
                      (implode (lit "exponent"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 11] 4),
                      (implode (lit "significand"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 11] 4),
                      (implode (lit "~"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4),
                      (implode (lit "sqrt"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4),
                      (implode (lit "abs"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4),
                      (implode (lit "="), 0,
                        Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 1] 4] 4),
                      (implode (lit ">="), 0,
                        Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 1] 4] 4),
                      (implode (lit ">"), 0,
                        Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 1] 4] 4),
                      (implode (lit "<="), 0,
                        Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 1] 4] 4),
                      (implode (lit "<"), 0,
                        Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 1] 4] 4),
                      (implode (lit "/"), 0,
                        Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4] 4),
                      (implode (lit "*"), 0,
                        Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4] 4),
                      (implode (lit "-"), 0,
                        Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4] 4),
                      (implode (lit "+"), 0,
                        Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4] 4),
                      (implode (lit "fma"), 0,
                        Infer_Tapp
                          [Infer_Tapp [] 14,
                            Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4] 4]
                          4),
                      (implode (lit "floor"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4),
                      (implode (lit "exp"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4),
                      (implode (lit "ln"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4),
                      (implode (lit "pow"), 0,
                        Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4] 4),
                      (implode (lit "toInt"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 5] 4),
                      (implode (lit "fromInt"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 14] 4),
                      (implode (lit "toString"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 8] 4),
                      (implode (lit "fromString"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 14] 15] 4),
                      (implode (lit "toWord"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 11] 4),
                      (implode (lit "fromWord"), 0, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 14] 4)]
                    []),
                (implode (lit "CommandLine"),
                  «namespace».Bind
                    [(implode (lit "arguments"), 0, Infer_Tapp [Infer_Tapp [] 9, Infer_Tapp [Infer_Tapp [] 8] 6] 4),
                      (implode (lit "name"), 0, Infer_Tapp [Infer_Tapp [] 9, Infer_Tapp [] 8] 4),
                      (implode (lit "cline"), 0, Infer_Tapp [Infer_Tapp [] 9, Infer_Tapp [Infer_Tapp [] 8] 6] 4)]
                    []),
                (implode (lit "Hashtable"),
                  «namespace».Bind
                    [(implode (lit "insert"), 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 25,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 9] 4] 4]
                          4),
                      (implode (lit "clear"), 2,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 25, Infer_Tapp [] 9] 4),
                      (implode (lit "empty"), 2,
                        Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 5] 4,
                                Infer_Tapp
                                  [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 16] 4] 4,
                                    Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 25]
                                  4]
                              4]
                          4),
                      (implode (lit "size"), 2,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 25, Infer_Tapp [] 5] 4),
                      (implode (lit "toAscList"), 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 25,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6]
                          4),
                      (implode (lit "lookup"), 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 25,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1] 15] 4]
                          4),
                      (implode (lit "delete"), 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 25,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 9] 4]
                          4)]
                    []),
                (implode (lit "Set"),
                  «namespace».Bind
                    [(implode (lit "insert"), 1,
                        Infer_Tapp
                          [Infer_Tvar_db 0,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [Infer_Tvar_db 0] 24] 4]
                          4),
                      (implode (lit "empty"), 1,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 16] 4] 4,
                            Infer_Tapp [Infer_Tvar_db 0] 24]
                          4),
                      (implode (lit "fold"), 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4,
                            Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tvar_db 1] 4]
                              4]
                          4),
                      (implode (lit "size"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [] 5] 4),
                      (implode (lit "null"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [] 1] 4),
                      (implode (lit "toList"), 1,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [Infer_Tvar_db 0] 6] 4),
                      (implode (lit "fromList"), 1,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 16] 4] 4,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 24] 4]
                          4),
                      (implode (lit "filter"), 1,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [Infer_Tvar_db 0] 24] 4]
                          4),
                      (implode (lit "map"), 1,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [Infer_Tvar_db 0] 24] 4]
                          4),
                      (implode (lit "translate"), 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 16] 4] 4,
                                Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [Infer_Tvar_db 1] 24] 4]
                              4]
                          4),
                      (implode (lit "exists"), 1,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [] 1] 4]
                          4),
                      (implode (lit "all"), 1,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [] 1] 4]
                          4),
                      (implode (lit "compare"), 1,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 24,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [] 16] 4]
                          4),
                      (implode (lit "isSubset"), 1,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 24,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [] 1] 4]
                          4),
                      (implode (lit "union"), 1,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 24,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [Infer_Tvar_db 0] 24] 4]
                          4),
                      (implode (lit "delete"), 1,
                        Infer_Tapp
                          [Infer_Tvar_db 0,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [Infer_Tvar_db 0] 24] 4]
                          4),
                      (implode (lit "member"), 1,
                        Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [] 1] 4] 4),
                      (implode (lit "singleton"), 1,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 16] 4] 4,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0] 24] 4]
                          4)]
                    []),
                (implode (lit "Map"),
                  «namespace».Bind
                    [(implode (lit "compare"), 3,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 16] 4] 4,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 0] 23,
                                Infer_Tapp [Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 1] 23, Infer_Tapp [] 16] 4]
                              4]
                          4),
                      (implode (lit "filter"), 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 0] 23,
                                Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 0] 23]
                              4]
                          4),
                      (implode (lit "filterWithKey"), 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 1] 4] 4,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                                Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23]
                              4]
                          4),
                      (implode (lit "exists"), 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 1] 4] 4,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23, Infer_Tapp [] 1] 4]
                          4),
                      (implode (lit "all"), 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 1] 4] 4,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23, Infer_Tapp [] 1] 4]
                          4),
                      (implode (lit "isSubmap"), 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23, Infer_Tapp [] 1] 4]
                          4),
                      (implode (lit "isSubmapBy"), 3,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 1] 4] 4,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 0] 23,
                                Infer_Tapp [Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 1] 23, Infer_Tapp [] 1] 4]
                              4]
                          4),
                      (implode (lit "fromList"), 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 16] 4] 4,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6,
                                Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23]
                              4]
                          4),
                      (implode (lit "toAscList"), 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6]
                          4),
                      (implode (lit "mapWithKey"), 3,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 2] 4] 4,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                                Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 2] 23]
                              4]
                          4),
                      (implode (lit "map"), 3,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 0] 23,
                                Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 1] 23]
                              4]
                          4),
                      (implode (lit "foldrWithKey"), 3,
                        Infer_Tapp
                          [Infer_Tapp
                              [Infer_Tvar_db 0,
                                Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 2] 4] 4]
                              4,
                            Infer_Tapp
                              [Infer_Tvar_db 2,
                                Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23, Infer_Tvar_db 2] 4]
                              4]
                          4),
                      (implode (lit "unionWithKey"), 2,
                        Infer_Tapp
                          [Infer_Tapp
                              [Infer_Tvar_db 0,
                                Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4]
                              4,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                                Infer_Tapp
                                  [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                                    Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23]
                                  4]
                              4]
                          4),
                      (implode (lit "unionWith"), 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4] 4,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 0] 23,
                                Infer_Tapp
                                  [Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 0] 23,
                                    Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 0] 23]
                                  4]
                              4]
                          4),
                      (implode (lit "union"), 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                                Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23]
                              4]
                          4),
                      (implode (lit "singleton"), 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 16] 4] 4,
                            Infer_Tapp
                              [Infer_Tvar_db 0,
                                Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23] 4]
                              4]
                          4),
                      (implode (lit "empty"), 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 16] 4] 4,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23]
                          4),
                      (implode (lit "size"), 2,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23, Infer_Tapp [] 5] 4),
                      (implode (lit "null"), 2,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23, Infer_Tapp [] 1] 4),
                      (implode (lit "delete"), 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23] 4]
                          4),
                      (implode (lit "insert"), 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                            Infer_Tapp
                              [Infer_Tvar_db 0,
                                Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23] 4]
                              4]
                          4),
                      (implode (lit "member"), 2,
                        Infer_Tapp
                          [Infer_Tvar_db 0,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23, Infer_Tapp [] 1] 4]
                          4),
                      (implode (lit "lookup"), 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1] 15] 4]
                          4),
                      (implode (lit "diff"), 3,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 2] 23,
                                Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23]
                              4]
                          4)]
                    []),
                (implode (lit "Array"),
                  «namespace».Bind
                    [(implode (lit "updateResize"), 1,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 0,
                            Infer_Tapp
                              [Infer_Tvar_db 0,
                                Infer_Tapp
                                  [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0] 0] 4] 4]
                              4]
                          4),
                      (implode (lit "lookup"), 1,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 0,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tvar_db 0] 4] 4]
                          4),
                      (implode (lit "collate"), 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 16] 4] 4,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tvar_db 0] 0,
                                Infer_Tapp [Infer_Tapp [Infer_Tvar_db 1] 0, Infer_Tapp [] 16] 4]
                              4]
                          4),
                      (implode (lit "all"), 1,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [] 1] 4]
                          4),
                      (implode (lit "exists"), 1,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [] 1] 4]
                          4),
                      (implode (lit "findi"), 1,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4] 4,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tvar_db 0] 0,
                                Infer_Tapp [Infer_Tapp [Infer_Tapp [] 5, Infer_Tvar_db 0] 9] 15]
                              4]
                          4),
                      (implode (lit "find"), 1,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [Infer_Tvar_db 0] 15] 4]
                          4),
                      (implode (lit "foldr"), 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4,
                            Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tvar_db 1] 4]
                              4]
                          4),
                      (implode (lit "foldri"), 2,
                        Infer_Tapp
                          [Infer_Tapp
                              [Infer_Tapp [] 5,
                                Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4]
                              4,
                            Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tvar_db 1] 4]
                              4]
                          4),
                      (implode (lit "foldl"), 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4,
                            Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tvar_db 1] 4]
                              4]
                          4),
                      (implode (lit "foldli"), 2,
                        Infer_Tapp
                          [Infer_Tapp
                              [Infer_Tapp [] 5,
                                Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4]
                              4,
                            Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tvar_db 1] 4]
                              4]
                          4),
                      (implode (lit "modifyi"), 1,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4] 4,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [] 9] 4]
                          4),
                      (implode (lit "modify"), 1,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [] 9] 4]
                          4),
                      (implode (lit "appi"), 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4] 4,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [] 9] 4]
                          4),
                      (implode (lit "app"), 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [] 9] 4]
                          4),
                      (implode (lit "copyVec"), 1,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 10,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 9] 4]
                              4]
                          4),
                      (implode (lit "copy"), 1,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 0,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 9] 4]
                              4]
                          4),
                      (implode (lit "tabulate"), 1,
                        Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp [Infer_Tapp [Infer_Tapp [] 5, Infer_Tvar_db 0] 4, Infer_Tapp [Infer_Tvar_db 0] 0]
                              4]
                          4),
                      (implode (lit "fromList"), 1,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 0] 4),
                      (implode (lit "subvector"), 1,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 0,
                            Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0] 10] 4]
                              4]
                          4),
                      (implode (lit "copyVecSlice"), 1,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 10,
                            Infer_Tapp
                              [Infer_Tapp [] 5,
                                Infer_Tapp
                                  [Infer_Tapp [] 5,
                                    Infer_Tapp
                                      [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 9] 4] 4]
                                  4]
                              4]
                          4),
                      (implode (lit "copySlice"), 1,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 0,
                            Infer_Tapp
                              [Infer_Tapp [] 5,
                                Infer_Tapp
                                  [Infer_Tapp [] 5,
                                    Infer_Tapp
                                      [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 9] 4] 4]
                                  4]
                              4]
                          4),
                      (implode (lit "update"), 1,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 0,
                            Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 9] 4] 4]
                          4),
                      (implode (lit "length"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [] 5] 4),
                      (implode (lit "sub"), 1,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tvar_db 0] 4] 4),
                      (implode (lit "arrayEmpty"), 1, Infer_Tapp [Infer_Tapp [] 9, Infer_Tapp [Infer_Tvar_db 0] 0] 4),
                      (implode (lit "array"), 1,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0] 0] 4] 4)]
                    []),
                (implode (lit "Word8Array"),
                  «namespace».Bind
                    [(implode (lit "findi"), 0,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 1] 4,
                            Infer_Tapp
                              [Infer_Tapp [] 13, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 12] 9] 15] 4]
                          4),
                      (implode (lit "substring"), 0,
                        Infer_Tapp
                          [Infer_Tapp [] 13,
                            Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 8] 4] 4]
                          4),
                      (implode (lit "copyVec"), 0,
                        Infer_Tapp
                          [Infer_Tapp [] 8,
                            Infer_Tapp
                              [Infer_Tapp [] 5,
                                Infer_Tapp
                                  [Infer_Tapp [] 5,
                                    Infer_Tapp [Infer_Tapp [] 13, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 9] 4] 4]
                                  4]
                              4]
                          4),
                      (implode (lit "copy"), 0,
                        Infer_Tapp
                          [Infer_Tapp [] 13,
                            Infer_Tapp
                              [Infer_Tapp [] 5,
                                Infer_Tapp
                                  [Infer_Tapp [] 5,
                                    Infer_Tapp [Infer_Tapp [] 13, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 9] 4] 4]
                                  4]
                              4]
                          4),
                      (implode (lit "updateBit"), 0,
                        Infer_Tapp
                          [Infer_Tapp [] 13,
                            Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 1, Infer_Tapp [] 9] 4] 4]
                          4),
                      (implode (lit "update"), 0,
                        Infer_Tapp
                          [Infer_Tapp [] 13,
                            Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 9] 4] 4]
                          4),
                      (implode (lit "length"), 0, Infer_Tapp [Infer_Tapp [] 13, Infer_Tapp [] 5] 4),
                      (implode (lit "subBit"), 0,
                        Infer_Tapp [Infer_Tapp [] 13, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4] 4),
                      (implode (lit "scanNeq"), 0,
                        Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp
                              [Infer_Tapp [] 5,
                                Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 13, Infer_Tapp [] 5] 4] 4]
                              4]
                          4),
                      (implode (lit "scanEq"), 0,
                        Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp
                              [Infer_Tapp [] 5,
                                Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 13, Infer_Tapp [] 5] 4] 4]
                              4]
                          4),
                      (implode (lit "sub"), 0,
                        Infer_Tapp [Infer_Tapp [] 13, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 12] 4] 4),
                      (implode (lit "array"), 0,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 13] 4] 4)]
                    []),
                (implode (lit "Word8"),
                  «namespace».Bind
                    [(implode (lit "ror"), 0,
                        Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 12] 4] 4),
                      (implode (lit "~>>"), 0,
                        Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 12] 4] 4),
                      (implode (lit ">>"), 0,
                        Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 12] 4] 4),
                      (implode (lit "<<"), 0,
                        Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 12] 4] 4),
                      (implode (lit ">="), 0,
                        Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 1] 4] 4),
                      (implode (lit "<="), 0,
                        Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 1] 4] 4),
                      (implode (lit ">"), 0,
                        Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 1] 4] 4),
                      (implode (lit "<"), 0,
                        Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 1] 4] 4),
                      (implode (lit "="), 0,
                        Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 1] 4] 4),
                      (implode (lit "-"), 0,
                        Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 12] 4] 4),
                      (implode (lit "+"), 0,
                        Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 12] 4] 4),
                      (implode (lit "notb"), 0, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 12] 4),
                      (implode (lit "xorb"), 0,
                        Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 12] 4] 4),
                      (implode (lit "orb"), 0,
                        Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 12] 4] 4),
                      (implode (lit "andb"), 0,
                        Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 12] 4] 4),
                      (implode (lit "toIntSigned"), 0, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 5] 4),
                      (implode (lit "toInt"), 0, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 5] 4),
                      (implode (lit "fromChar"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 12] 4),
                      (implode (lit "fromInt"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 12] 4)]
                    []),
                (implode (lit "Word64"),
                  «namespace».Bind
                    [(implode (lit "concatAll"), 0,
                        Infer_Tapp
                          [Infer_Tapp [] 12,
                            Infer_Tapp
                              [Infer_Tapp [] 12,
                                Infer_Tapp
                                  [Infer_Tapp [] 12,
                                    Infer_Tapp
                                      [Infer_Tapp [] 12,
                                        Infer_Tapp
                                          [Infer_Tapp [] 12,
                                            Infer_Tapp
                                              [Infer_Tapp [] 12,
                                                Infer_Tapp
                                                  [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 11] 4] 4]
                                              4]
                                          4]
                                      4]
                                  4]
                              4]
                          4),
                      (implode (lit "ror"), 0,
                        Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 11] 4] 4),
                      (implode (lit "~>>"), 0,
                        Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 11] 4] 4),
                      (implode (lit ">>"), 0,
                        Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 11] 4] 4),
                      (implode (lit "<<"), 0,
                        Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 11] 4] 4),
                      (implode (lit ">="), 0,
                        Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 1] 4] 4),
                      (implode (lit "<="), 0,
                        Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 1] 4] 4),
                      (implode (lit ">"), 0,
                        Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 1] 4] 4),
                      (implode (lit "<"), 0,
                        Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 1] 4] 4),
                      (implode (lit "="), 0,
                        Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 1] 4] 4),
                      (implode (lit "-"), 0,
                        Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 11] 4] 4),
                      (implode (lit "+"), 0,
                        Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 11] 4] 4),
                      (implode (lit "notb"), 0, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 11] 4),
                      (implode (lit "xorb"), 0,
                        Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 11] 4] 4),
                      (implode (lit "orb"), 0,
                        Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 11] 4] 4),
                      (implode (lit "andb"), 0,
                        Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 11] 4] 4),
                      (implode (lit "toIntSigned"), 0, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 5] 4),
                      (implode (lit "toInt"), 0, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 5] 4),
                      (implode (lit "fromInt"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 11] 4)]
                    []),
                (implode (lit "Char"),
                  «namespace».Bind
                    [(implode (lit "contains"), 0,
                        Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4] 4),
                      (implode (lit "some"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 2] 15] 4),
                      (implode (lit "fromByte"), 0, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 2] 4),
                      (implode (lit "isAlphaNum"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4),
                      (implode (lit "isAlpha"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4),
                      (implode (lit "isDigit"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4),
                      (implode (lit "isUpper"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4),
                      (implode (lit "isLower"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4),
                      (implode (lit "isSpace"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4),
                      (implode (lit ">="), 0,
                        Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4] 4),
                      (implode (lit "<="), 0,
                        Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4] 4),
                      (implode (lit ">"), 0,
                        Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4] 4),
                      (implode (lit "<"), 0,
                        Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4] 4),
                      (implode (lit "="), 0,
                        Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4] 4),
                      (implode (lit "chr"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 2] 4),
                      (implode (lit "ord"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 5] 4)]
                    []),
                (implode (lit "Rat"),
                  «namespace».Bind
                    [(implode (lit "is_int"), 0, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 1] 4),
                      (implode (lit "ceiling"), 0, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 5] 4),
                      (implode (lit "floor"), 0, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 5] 4),
                      (implode (lit "denominator"), 0, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 5] 4),
                      (implode (lit "numerator"), 0, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 5] 4),
                      (implode (lit "pp_rat"), 0, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 19] 4),
                      (implode (lit "toString"), 0, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 8] 4),
                      (implode (lit "/"), 0,
                        Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 21] 4] 4),
                      (implode (lit "inv"), 0, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 21] 4),
                      (implode (lit "*"), 0,
                        Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 21] 4] 4),
                      (implode (lit "~"), 0, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 21] 4),
                      (implode (lit "-"), 0,
                        Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 21] 4] 4),
                      (implode (lit "+"), 0,
                        Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 21] 4] 4),
                      (implode (lit "max"), 0,
                        Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 21] 4] 4),
                      (implode (lit "min"), 0,
                        Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 21] 4] 4),
                      (implode (lit "compare"), 0,
                        Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 16] 4] 4),
                      (implode (lit ">"), 0,
                        Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 1] 4] 4),
                      (implode (lit "<"), 0,
                        Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 1] 4] 4),
                      (implode (lit ">="), 0,
                        Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 1] 4] 4),
                      (implode (lit "<="), 0,
                        Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 1] 4] 4),
                      (implode (lit "fromInt"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 21] 4)]
                    []),
                (implode (lit "PrettyPrinter"),
                  «namespace».Bind
                    [(implode (lit "pp_default_type"), 1, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4),
                      (implode (lit "pp_pp_data"), 0, Infer_Tapp [Infer_Tapp [] 19, Infer_Tapp [] 19] 4),
                      (implode (lit "pp_app_list"), 1,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 18, Infer_Tapp [] 19] 4]
                          4),
                      (implode (lit "pp_string"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 19] 4),
                      (implode (lit "pp_char"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 19] 4),
                      (implode (lit "pp_bool"), 0, Infer_Tapp [Infer_Tapp [] 1, Infer_Tapp [] 19] 4),
                      (implode (lit "pp_list"), 1,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [] 19] 4]
                          4),
                      (implode (lit "unprintable"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 19] 4),
                      (implode (lit "failure_message"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 19] 4),
                      (implode (lit "val_hidden_type"), 0,
                        Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 19] 4] 4),
                      (implode (lit "val_eq"), 1,
                        Infer_Tapp
                          [Infer_Tapp [] 8,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4,
                                Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 19] 4] 4]
                              4]
                          4),
                      (implode (lit "val_eq"), 1,
                        Infer_Tapp
                          [Infer_Tapp [] 8,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4,
                                Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 19] 4] 4]
                              4]
                          4),
                      (implode (lit "app_block"), 0,
                        Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 19] 6, Infer_Tapp [] 19] 4] 4),
                      (implode (lit "spaced_block"), 0, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 19] 6, Infer_Tapp [] 19] 4),
                      (implode (lit "tuple"), 0, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 19] 6, Infer_Tapp [] 19] 4),
                      (implode (lit "token"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 19] 4),
                      (implode (lit "no_parens"), 0, Infer_Tapp [Infer_Tapp [] 19, Infer_Tapp [] 19] 4),
                      (implode (lit "toAppList"), 0, Infer_Tapp [Infer_Tapp [] 19, Infer_Tapp [Infer_Tapp [] 8] 18] 4)]
                    []),
                (implode (lit "Int"),
                  «namespace».Bind
                    [(implode (lit "compare"), 0,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 16] 4] 4),
                      (implode (lit "gcd"), 0,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
                      (implode (lit "fromNatString"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 5] 15] 4),
                      (implode (lit "fromString"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 5] 15] 4),
                      (implode (lit "toString"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 8] 4),
                      (implode (lit "int_to_string"), 0,
                        Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 8] 4] 4),
                      (implode (lit "abs"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4),
                      (implode (lit "~"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4),
                      (implode (lit ">="), 0,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4] 4),
                      (implode (lit "<="), 0,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4] 4),
                      (implode (lit ">"), 0,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4] 4),
                      (implode (lit "<"), 0,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4] 4),
                      (implode (lit "rem"), 0,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
                      (implode (lit "quot"), 0,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
                      (implode (lit "mod"), 0,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
                      (implode (lit "div"), 0,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
                      (implode (lit "*"), 0,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
                      (implode (lit "-"), 0,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
                      (implode (lit "+"), 0,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4)]
                    []),
                (implode (lit "Pair"),
                  «namespace».Bind
                    [(implode (lit "compare"), 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 16] 4] 4,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tvar_db 2, Infer_Tapp [Infer_Tvar_db 3, Infer_Tapp [] 16] 4] 4,
                                Infer_Tapp
                                  [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 2] 9,
                                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 3] 9, Infer_Tapp [] 16] 4]
                                  4]
                              4]
                          4),
                      (implode (lit "toString"), 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 8] 4,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 8] 4,
                                Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9, Infer_Tapp [] 8] 4]
                              4]
                          4),
                      (implode (lit "map"), 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 3] 4,
                                Infer_Tapp
                                  [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 2] 9,
                                    Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 3] 9]
                                  4]
                              4]
                          4)]
                    []),
                (implode (lit "Bool"),
                  «namespace».Bind
                    [(implode (lit "compare"), 0,
                        Infer_Tapp [Infer_Tapp [] 1, Infer_Tapp [Infer_Tapp [] 1, Infer_Tapp [] 16] 4] 4),
                      (implode (lit "fromString"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 1] 15] 4),
                      (implode (lit "toString"), 0, Infer_Tapp [Infer_Tapp [] 1, Infer_Tapp [] 8] 4),
                      (implode (lit "="), 0,
                        Infer_Tapp [Infer_Tapp [] 1, Infer_Tapp [Infer_Tapp [] 1, Infer_Tapp [] 1] 4] 4),
                      (implode (lit "not"), 0, Infer_Tapp [Infer_Tapp [] 1, Infer_Tapp [] 1] 4)]
                    []),
                (implode (lit "String"),
                  «namespace».Bind
                    [(implode (lit "escape_char"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 8] 4),
                      (implode (lit "escape_str"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 8] 4),
                      (implode (lit "char_escape_seq"), 0,
                        Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 8] 15] 4),
                      (implode (lit "collate"), 0,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 16] 4] 4,
                            Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 16] 4] 4]
                          4),
                      (implode (lit "compare"), 0,
                        Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 16] 4] 4),
                      (implode (lit "isPrefix"), 0,
                        Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4),
                      (implode (lit "isSuffix"), 0,
                        Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4),
                      (implode (lit "isSubstring"), 0,
                        Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4),
                      (implode (lit "isSubstring"), 0,
                        Infer_Tapp
                          [Infer_Tapp [] 8,
                            Infer_Tapp
                              [Infer_Tapp [] 8,
                                Infer_Tapp
                                  [Infer_Tapp [] 5,
                                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4] 4]
                                  4]
                              4]
                          4),
                      (implode (lit "findi"), 0,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4,
                            Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 5] 15] 4]
                              4]
                          4),
                      (implode (lit "fields"), 0,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4,
                            Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8] 6] 4]
                          4),
                      (implode (lit "tokens"), 0,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4,
                            Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8] 6] 4]
                          4),
                      (implode (lit "split"), 0,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4,
                            Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 8] 9] 4]
                          4),
                      (implode (lit "translate"), 0,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 2] 4,
                            Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 8] 4]
                          4),
                      (implode (lit "str"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 8] 4),
                      (implode (lit "concatWith"), 0,
                        Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8] 6, Infer_Tapp [] 8] 4] 4),
                      (implode (lit "extract"), 0,
                        Infer_Tapp
                          [Infer_Tapp [] 8,
                            Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 5] 15, Infer_Tapp [] 8] 4]
                              4]
                          4),
                      (implode (lit "="), 0,
                        Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4),
                      (implode (lit "^"), 0,
                        Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 8] 4] 4),
                      (implode (lit "strcat"), 0,
                        Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 8] 4] 4),
                      (implode (lit "substring"), 0,
                        Infer_Tapp
                          [Infer_Tapp [] 8,
                            Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 8] 4] 4]
                          4),
                      (implode (lit "concat"), 0, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8] 6, Infer_Tapp [] 8] 4),
                      (implode (lit "size"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 5] 4),
                      (implode (lit "explode"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 2] 6] 4),
                      (implode (lit "implode"), 0, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 2] 6, Infer_Tapp [] 8] 4),
                      (implode (lit "scanNeq"), 0,
                        Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp
                              [Infer_Tapp [] 5,
                                Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 5] 4] 4]
                              4]
                          4),
                      (implode (lit "scanEq"), 0,
                        Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp
                              [Infer_Tapp [] 5,
                                Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 5] 4] 4]
                              4]
                          4),
                      (implode (lit "sub"), 0,
                        Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 2] 4] 4),
                      (implode (lit ">="), 0,
                        Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4),
                      (implode (lit ">"), 0,
                        Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4),
                      (implode (lit "<="), 0,
                        Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4),
                      (implode (lit "<"), 0,
                        Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4)]
                    [(implode (lit "Fast"),
                        «namespace».Bind
                          [(implode (lit "compare"), 0,
                              Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 16] 4] 4),
                            (implode (lit ">="), 0,
                              Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4),
                            (implode (lit ">"), 0,
                              Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4),
                            (implode (lit "<="), 0,
                              Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4),
                            (implode (lit "<"), 0,
                              Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4)]
                          [])]),
                (implode (lit "Vector"),
                  «namespace».Bind
                    [(implode (lit "collate"), 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 16] 4] 4,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tvar_db 0] 10,
                                Infer_Tapp [Infer_Tapp [Infer_Tvar_db 1] 10, Infer_Tapp [] 16] 4]
                              4]
                          4),
                      (implode (lit "all"), 1,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 10, Infer_Tapp [] 1] 4]
                          4),
                      (implode (lit "exists"), 1,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 10, Infer_Tapp [] 1] 4]
                          4),
                      (implode (lit "find"), 1,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 10, Infer_Tapp [Infer_Tvar_db 0] 15] 4]
                          4),
                      (implode (lit "findi"), 1,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4] 4,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tvar_db 0] 10,
                                Infer_Tapp [Infer_Tapp [Infer_Tapp [] 5, Infer_Tvar_db 0] 9] 15]
                              4]
                          4),
                      (implode (lit "foldr"), 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4,
                            Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 10, Infer_Tvar_db 1] 4]
                              4]
                          4),
                      (implode (lit "foldri"), 2,
                        Infer_Tapp
                          [Infer_Tapp
                              [Infer_Tapp [] 5,
                                Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4]
                              4,
                            Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 10, Infer_Tvar_db 1] 4]
                              4]
                          4),
                      (implode (lit "foldl"), 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 0] 4] 4,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 1] 10, Infer_Tvar_db 0] 4]
                              4]
                          4),
                      (implode (lit "foldli"), 2,
                        Infer_Tapp
                          [Infer_Tapp
                              [Infer_Tapp [] 5,
                                Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4]
                              4,
                            Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 10, Infer_Tvar_db 1] 4]
                              4]
                          4),
                      (implode (lit "mapi"), 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 10,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4] 4,
                                Infer_Tapp [Infer_Tvar_db 1] 10]
                              4]
                          4),
                      (implode (lit "map"), 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 10,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4, Infer_Tapp [Infer_Tvar_db 1] 10]
                              4]
                          4),
                      (implode (lit "concat"), 1,
                        Infer_Tapp [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 10] 6, Infer_Tapp [Infer_Tvar_db 0] 10] 4),
                      (implode (lit "update"), 1,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 10,
                            Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0] 10] 4]
                              4]
                          4),
                      (implode (lit "toList"), 1,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 10, Infer_Tapp [Infer_Tvar_db 0] 6] 4),
                      (implode (lit "tabulate"), 1,
                        Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp [Infer_Tapp [Infer_Tapp [] 5, Infer_Tvar_db 0] 4, Infer_Tapp [Infer_Tvar_db 0] 10]
                              4]
                          4),
                      (implode (lit "subvector"), 1,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 10,
                            Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0] 10] 4]
                              4]
                          4),
                      (implode (lit "sub"), 1,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 10, Infer_Tapp [Infer_Tapp [] 5, Infer_Tvar_db 0] 4] 4),
                      (implode (lit "length"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 10, Infer_Tapp [] 5] 4),
                      (implode (lit "fromList"), 1,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 10] 4)]
                    []),
                (implode (lit "Alist"),
                  «namespace».Bind
                    [(implode (lit "delete"), 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6]
                              4]
                          4),
                      (implode (lit "map"), 3,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 0] 9] 6,
                                Infer_Tapp [Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 1] 9] 6]
                              4]
                          4),
                      (implode (lit "every"), 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9, Infer_Tapp [] 1] 4,
                            Infer_Tapp [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6, Infer_Tapp [] 1]
                              4]
                          4),
                      (implode (lit "every"), 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 6,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9, Infer_Tapp [] 1] 4,
                                Infer_Tapp
                                  [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6, Infer_Tapp [] 1] 4]
                              4]
                          4),
                      (implode (lit "update"), 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9,
                                Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6]
                              4]
                          4),
                      (implode (lit "lookup"), 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1] 15] 4]
                          4)]
                    []),
                (implode (lit "List"),
                  «namespace».Bind
                    [(implode (lit "sort"), 1,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4] 4,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                          4),
                      (implode (lit "compare"), 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 16] 4] 4,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tvar_db 0] 6,
                                Infer_Tapp [Infer_Tapp [Infer_Tvar_db 1] 6, Infer_Tapp [] 16] 4]
                              4]
                          4),
                      (implode (lit "update"), 1,
                        Infer_Tapp
                          [Infer_Tvar_db 0,
                            Infer_Tapp
                              [Infer_Tapp [] 5,
                                Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                              4]
                          4),
                      (implode (lit "split"), 1,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tvar_db 0] 6,
                                Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 9]
                              4]
                          4),
                      (implode (lit "splitAtPki"), 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4] 4,
                            Infer_Tapp
                              [Infer_Tapp
                                  [Infer_Tapp [Infer_Tvar_db 0] 6,
                                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tvar_db 1] 4]
                                  4,
                                Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tvar_db 1] 4]
                              4]
                          4),
                      (implode (lit "front"), 1,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4),
                      (implode (lit "isPrefix"), 1,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [] 1] 4]
                          4),
                      (implode (lit "all_distinct"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [] 1] 4),
                      (implode (lit "pad_left"), 1,
                        Infer_Tapp
                          [Infer_Tvar_db 0,
                            Infer_Tapp
                              [Infer_Tapp [] 5,
                                Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                              4]
                          4),
                      (implode (lit "pad_right"), 1,
                        Infer_Tapp
                          [Infer_Tvar_db 0,
                            Infer_Tapp
                              [Infer_Tapp [] 5,
                                Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                              4]
                          4),
                      (implode (lit "unzip"), 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 1] 6] 9]
                          4),
                      (implode (lit "sum"), 0, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 5] 6, Infer_Tapp [] 5] 4),
                      (implode (lit "member"), 1,
                        Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [] 1] 4] 4),
                      (implode (lit "zip"), 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 1] 6] 9,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6]
                          4),
                      (implode (lit "collate"), 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 16] 4] 4,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tvar_db 0] 6,
                                Infer_Tapp [Infer_Tapp [Infer_Tvar_db 1] 6, Infer_Tapp [] 16] 4]
                              4]
                          4),
                      (implode (lit "tabulate"), 1,
                        Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp [Infer_Tapp [Infer_Tapp [] 5, Infer_Tvar_db 0] 4, Infer_Tapp [Infer_Tvar_db 0] 6]
                              4]
                          4),
                      (implode (lit "tabulate"), 1,
                        Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp
                              [Infer_Tapp [] 5,
                                Infer_Tapp
                                  [Infer_Tapp [Infer_Tapp [] 5, Infer_Tvar_db 0] 4,
                                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                                  4]
                              4]
                          4),
                      (implode (lit "genlist"), 1,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [] 5, Infer_Tvar_db 0] 4,
                            Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                          4),
                      (implode (lit "snoc"), 1,
                        Infer_Tapp
                          [Infer_Tvar_db 0, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                          4),
                      (implode (lit "all"), 1,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [] 1] 4]
                          4),
                      (implode (lit "exists"), 1,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [] 1] 4]
                          4),
                      (implode (lit "foldri"), 2,
                        Infer_Tapp
                          [Infer_Tapp
                              [Infer_Tapp [] 5,
                                Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4]
                              4,
                            Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tvar_db 1] 4]
                              4]
                          4),
                      (implode (lit "foldr"), 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4,
                            Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tvar_db 1] 4]
                              4]
                          4),
                      (implode (lit "foldli"), 2,
                        Infer_Tapp
                          [Infer_Tapp
                              [Infer_Tapp [] 5,
                                Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4]
                              4,
                            Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tvar_db 1] 4]
                              4]
                          4),
                      (implode (lit "foldl"), 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4,
                            Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tvar_db 1] 4]
                              4]
                          4),
                      (implode (lit "partition"), 1,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tvar_db 0] 6,
                                Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 9]
                              4]
                          4),
                      (implode (lit "filter"), 1,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                          4),
                      (implode (lit "find"), 1,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 15] 4]
                          4),
                      (implode (lit "app"), 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [] 9] 4]
                          4),
                      (implode (lit "mapPartial"), 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1] 15] 4,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 1] 6] 4]
                          4),
                      (implode (lit "mapi"), 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4] 4,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 1] 6] 4]
                          4),
                      (implode (lit "map"), 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 1] 6] 4]
                          4),
                      (implode (lit "intersperse"), 1,
                        Infer_Tapp
                          [Infer_Tvar_db 0, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                          4),
                      (implode (lit "concat"), 1,
                        Infer_Tapp [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4),
                      (implode (lit "cmp"), 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 16] 4] 4,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tvar_db 0] 6,
                                Infer_Tapp [Infer_Tapp [Infer_Tvar_db 1] 6, Infer_Tapp [] 16] 4]
                              4]
                          4),
                      (implode (lit "dropUntil"), 1,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                          4),
                      (implode (lit "takeUntil"), 1,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                          4),
                      (implode (lit "drop"), 1,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                          4),
                      (implode (lit "take"), 1,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                          4),
                      (implode (lit "nth"), 1,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tapp [] 5, Infer_Tvar_db 0] 4] 4),
                      (implode (lit "getItem"), 1,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 6,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0] 6] 9] 15]
                          4),
                      (implode (lit "last"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tvar_db 0] 4),
                      (implode (lit "tl"), 1,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4),
                      (implode (lit "hd"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tvar_db 0] 4),
                      (implode (lit "@"), 1,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 6,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                          4),
                      (implode (lit "flatRev"), 1,
                        Infer_Tapp [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4),
                      (implode (lit "filterRev"), 1,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                          4),
                      (implode (lit "mapRev"), 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 1] 6] 4]
                          4),
                      (implode (lit "rev"), 1,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4),
                      (implode (lit "length"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [] 5] 4),
                      (implode (lit "null"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [] 1] 4)]
                    []),
                (implode (lit "Option"),
                  «namespace».Bind
                    [(implode (lit "filter"), 1,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0] 15] 4]
                          4),
                      (implode (lit "compare"), 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 16] 4] 4,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tvar_db 0] 15,
                                Infer_Tapp [Infer_Tapp [Infer_Tvar_db 1] 15, Infer_Tapp [] 16] 4]
                              4]
                          4),
                      (implode (lit "map2"), 3,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 2] 4] 4,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tvar_db 0] 15,
                                Infer_Tapp [Infer_Tapp [Infer_Tvar_db 1] 15, Infer_Tapp [Infer_Tvar_db 2] 15] 4]
                              4]
                          4),
                      (implode (lit "isNone"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 15, Infer_Tapp [] 1] 4),
                      (implode (lit "composePartial"), 3,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1] 15] 4,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tvar_db 2, Infer_Tapp [Infer_Tvar_db 0] 15] 4,
                                Infer_Tapp [Infer_Tvar_db 2, Infer_Tapp [Infer_Tvar_db 1] 15] 4]
                              4]
                          4),
                      (implode (lit "compose"), 3,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tvar_db 2, Infer_Tapp [Infer_Tvar_db 0] 15] 4,
                                Infer_Tapp [Infer_Tvar_db 2, Infer_Tapp [Infer_Tvar_db 1] 15] 4]
                              4]
                          4),
                      (implode (lit "mapPartial"), 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1] 15] 4,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 15, Infer_Tapp [Infer_Tvar_db 1] 15] 4]
                          4),
                      (implode (lit "map"), 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 15, Infer_Tapp [Infer_Tvar_db 1] 15] 4]
                          4),
                      (implode (lit "join"), 1,
                        Infer_Tapp [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 15] 15, Infer_Tapp [Infer_Tvar_db 0] 15] 4),
                      (implode (lit "valOf"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 15, Infer_Tvar_db 0] 4),
                      (implode (lit "isSome"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 15, Infer_Tapp [] 1] 4),
                      (implode (lit "getOpt"), 1,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 15, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4] 4)]
                    []),
                (implode (lit "Runtime"),
                  «namespace».Bind
                    [(implode (lit "ptrEq"), 1,
                        Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4] 4),
                      (implode (lit "customFFI"), 0,
                        Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 13, Infer_Tapp [] 9] 4] 4),
                      (implode (lit "assert"), 0,
                        Infer_Tapp [Infer_Tapp [] 1, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 9] 4] 4),
                      (implode (lit "abort"), 0, Infer_Tapp [Infer_Tapp [] 9, Infer_Tapp [] 9] 4),
                      (implode (lit "exit"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 9] 4),
                      (implode (lit "debugMsg"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 9] 4),
                      (implode (lit "fail"), 0, Infer_Tapp [Infer_Tapp [] 9, Infer_Tapp [] 9] 4),
                      (implode (lit "fullGC"), 0, Infer_Tapp [Infer_Tapp [] 9, Infer_Tapp [] 9] 4)]
                    [])],
          inf_c :=
            «namespace».Bind
              [(implode (lit "Interrupt"), [], [], 3), (implode (lit "Newaxiom"), [], [Tapp [] 55], 57),
                (implode (lit "Newconst"), [], [Tapp [] 8, Tapp [] 54], 57),
                (implode (lit "Newtype"), [], [Tapp [] 8, Tapp [] 5], 57),
                (implode (lit "Typedefn"), [], [Tapp [] 8, Tapp [] 55, Tapp [] 8, Tapp [] 8], 57),
                (implode (lit "Constspec"), [], [Tapp [Tapp [Tapp [] 8, Tapp [] 55] 9] 6, Tapp [] 55], 57),
                (implode (lit "Clash"), [], [Tapp [] 55], 3), (implode (lit "Failure"), [], [Tapp [] 8], 3),
                (implode (lit "Sequent"), [], [Tapp [Tapp [] 55] 6, Tapp [] 55], 56),
                (implode (lit "Abs"), [], [Tapp [] 55, Tapp [] 55], 55),
                (implode (lit "Comb"), [], [Tapp [] 55, Tapp [] 55], 55),
                (implode (lit "Const"), [], [Tapp [] 8, Tapp [] 54], 55),
                (implode (lit "Var"), [], [Tapp [] 8, Tapp [] 54], 55),
                (implode (lit "Tyapp"), [], [Tapp [] 8, Tapp [Tapp [] 54] 6], 54),
                (implode (lit "Tyvar"), [], [Tapp [] 8], 54),
                (implode (lit "Map"), [implode (lit "'a"), implode (lit "'b")],
                  [Tapp [Tvar (implode (lit "'a")), Tapp [Tvar (implode (lit "'a")), Tapp [] 16] 4] 4,
                    Tapp [Tvar (implode (lit "'a")), Tvar (implode (lit "'b"))] 22],
                  23),
                (implode (lit "Bin"), [implode (lit "'k"), implode (lit "'w")],
                  [Tapp [] 5, Tvar (implode (lit "'k")), Tvar (implode (lit "'w")),
                    Tapp [Tvar (implode (lit "'k")), Tvar (implode (lit "'w"))] 22,
                    Tapp [Tvar (implode (lit "'k")), Tvar (implode (lit "'w"))] 22],
                  22),
                (implode (lit "Tip"), [implode (lit "'k"), implode (lit "'w")], [], 22),
                (implode (lit "Fail"), [], [Tapp [] 8], 3), (implode (lit "Nil"), [implode (lit "'a")], [], 18),
                (implode (lit "Append"), [implode (lit "'a")],
                  [Tapp [Tvar (implode (lit "'a"))] 18, Tapp [Tvar (implode (lit "'a"))] 18], 18),
                (implode (lit "List"), [implode (lit "'a")], [Tapp [Tvar (implode (lit "'a"))] 6], 18),
                (implode (lit "Inr"), [implode (lit "'a"), implode (lit "'b")], [Tvar (implode (lit "'b"))], 17),
                (implode (lit "Inl"), [implode (lit "'a"), implode (lit "'b")], [Tvar (implode (lit "'a"))], 17),
                (implode (lit "Greater"), [], [], 16), (implode (lit "Equal"), [], [], 16),
                (implode (lit "Less"), [], [], 16),
                (implode (lit "Some"), [implode (lit "'a")], [Tvar (implode (lit "'a"))], 15),
                (implode (lit "None"), [implode (lit "'a")], [], 15),
                (implode (lit "::"), [implode (lit "'a")],
                  [Tvar (implode (lit "'a")), Tapp [Tvar (implode (lit "'a"))] 6], 6),
                (implode (lit "[]"), [implode (lit "'a")], [], 6), (implode (lit "True"), [], [], 1),
                (implode (lit "False"), [], [], 1), (implode (lit "Subscript"), [], [], 3),
                (implode (lit "Div"), [], [], 3), (implode (lit "Chr"), [], [], 3), (implode (lit "Bind"), [], [], 3)]
              [(implode (lit "Repl"), «namespace».Bind [] []), (implode (lit "Interrupt"), «namespace».Bind [] []),
                (implode (lit "Kernel"), «namespace».Bind [] []), (implode (lit "AstSexp"), «namespace».Bind [] []),
                (implode (lit "Ast"),
                  «namespace».Bind
                    [(implode (lit "Dopen"), [], [Tapp [] 49, Tapp [Tapp [] 8] 6], 52),
                      (implode (lit "Denv"), [], [Tapp [] 8], 52),
                      (implode (lit "Dlocal"), [], [Tapp [Tapp [] 52] 6, Tapp [Tapp [] 52] 6], 52),
                      (implode (lit "Dmod"), [], [Tapp [] 8, Tapp [Tapp [] 52] 6], 52),
                      (implode (lit "Dexn"), [], [Tapp [] 49, Tapp [] 8, Tapp [Tapp [] 36] 6], 52),
                      (implode (lit "Dtabbrev"), [], [Tapp [] 49, Tapp [Tapp [] 8] 6, Tapp [] 8, Tapp [] 36], 52),
                      (implode (lit "Dtype"), [],
                        [Tapp [] 49,
                          Tapp
                            [Tapp
                                [Tapp [Tapp [] 8] 6, Tapp [Tapp [] 8, Tapp [Tapp [Tapp [] 8, Tapp [Tapp [] 36] 6] 9] 6] 9]
                                9]
                            6],
                        52),
                      (implode (lit "Dletrec"), [],
                        [Tapp [] 49, Tapp [Tapp [Tapp [] 8, Tapp [Tapp [] 8, Tapp [] 51] 9] 9] 6], 52),
                      (implode (lit "Dlet"), [], [Tapp [] 49, Tapp [] 37, Tapp [] 51], 52),
                      (implode (lit "Assert"), [], [Tapp [] 51, Tapp [] 50], 51),
                      (implode (lit "Open"), [], [Tapp [Tapp [] 8] 6, Tapp [] 51], 51),
                      (implode (lit "Lannot"), [], [Tapp [] 51, Tapp [] 49], 51),
                      (implode (lit "Tannot"), [], [Tapp [] 51, Tapp [] 36], 51),
                      (implode (lit "Letrec"), [],
                        [Tapp [Tapp [Tapp [] 8, Tapp [Tapp [] 8, Tapp [] 51] 9] 9] 6, Tapp [] 51], 51),
                      (implode (lit "Let"), [], [Tapp [Tapp [] 8] 15, Tapp [] 51, Tapp [] 51], 51),
                      (implode (lit "Mat"), [], [Tapp [] 51, Tapp [Tapp [Tapp [] 37, Tapp [] 51] 9] 6], 51),
                      (implode (lit "If"), [], [Tapp [] 51, Tapp [] 51, Tapp [] 51], 51),
                      (implode (lit "Log"), [], [Tapp [] 38, Tapp [] 51, Tapp [] 51], 51),
                      (implode (lit "App"), [], [Tapp [] 48, Tapp [Tapp [] 51] 6], 51),
                      (implode (lit "Fun"), [], [Tapp [] 8, Tapp [] 51], 51),
                      (implode (lit "Ident"), [], [Tapp [Tapp [] 8, Tapp [] 8] 35], 51),
                      (implode (lit "Con"), [], [Tapp [Tapp [Tapp [] 8, Tapp [] 8] 35] 15, Tapp [Tapp [] 51] 6], 51),
                      (implode (lit "Lit"), [], [Tapp [] 34], 51),
                      (implode (lit "Handle"), [], [Tapp [] 51, Tapp [Tapp [Tapp [] 37, Tapp [] 51] 9] 6], 51),
                      (implode (lit "Raise"), [], [Tapp [] 51], 51), (implode (lit "Lista"), [], [Tapp [] 50], 50),
                      (implode (lit "Tuplea"), [], [Tapp [Tapp [] 50] 6], 50),
                      (implode (lit "Consa"), [], [Tapp [Tapp [] 8, Tapp [] 8] 35], 50),
                      (implode (lit "Prima"), [], [Tapp [] 41], 50), (implode (lit "Anya"), [], [], 50),
                      (implode (lit "Locs"), [], [Tapp [Tapp [] 5, Tapp [] 5] 9, Tapp [Tapp [] 5, Tapp [] 5] 9], 49),
                      (implode (lit "Nolocs"), [], [], 49), (implode (lit "Env_id"), [], [], 48),
                      (implode (lit "Eval"), [], [], 48), (implode (lit "Ffi"), [], [Tapp [] 8], 48),
                      (implode (lit "Configgc"), [], [], 48), (implode (lit "Listappend"), [], [], 48),
                      (implode (lit "Thunkop"), [], [Tapp [] 47], 48), (implode (lit "Aw8updatebit_unsafe"), [], [], 48),
                      (implode (lit "Aw8subbit_unsafe"), [], [], 48), (implode (lit "Aw8update_unsafe"), [], [], 48),
                      (implode (lit "Aw8sub_unsafe"), [], [], 48), (implode (lit "Aupdate_unsafe"), [], [], 48),
                      (implode (lit "Asub_unsafe"), [], [], 48), (implode (lit "Vsub_unsafe"), [], [], 48),
                      (implode (lit "Strsub_unsafe"), [], [], 48), (implode (lit "Aupdate"), [], [], 48),
                      (implode (lit "Alength"), [], [], 48), (implode (lit "Asub"), [], [], 48),
                      (implode (lit "Aallocfixed"), [], [], 48), (implode (lit "Aallocempty"), [], [], 48),
                      (implode (lit "Aalloc"), [], [], 48), (implode (lit "Vlength"), [], [], 48),
                      (implode (lit "Vsub"), [], [], 48), (implode (lit "Vfromlist"), [], [], 48),
                      (implode (lit "Strcat"), [], [], 48), (implode (lit "Strscanneq"), [], [], 48),
                      (implode (lit "Strscaneq"), [], [], 48), (implode (lit "Strlen"), [], [], 48),
                      (implode (lit "Strsub"), [], [], 48), (implode (lit "Explode"), [], [], 48),
                      (implode (lit "Implode"), [], [], 48), (implode (lit "Xoraw8str_unsafe"), [], [], 48),
                      (implode (lit "Copyarrarr"), [], [], 48), (implode (lit "Copyarrvec"), [], [], 48),
                      (implode (lit "Copyvecarr"), [], [], 48), (implode (lit "Copyvecvec"), [], [], 48),
                      (implode (lit "Copyaw8aw8"), [], [], 48), (implode (lit "Copyaw8str"), [], [], 48),
                      (implode (lit "Copystraw8"), [], [], 48), (implode (lit "Copystrstr"), [], [], 48),
                      (implode (lit "Aw8updatebit"), [], [], 48), (implode (lit "Aw8subbit"), [], [], 48),
                      (implode (lit "Aw8update"), [], [], 48), (implode (lit "Aw8scanneq"), [], [], 48),
                      (implode (lit "Aw8scaneq"), [], [], 48), (implode (lit "Aw8length"), [], [], 48),
                      (implode (lit "Aw8sub"), [], [], 48), (implode (lit "Aw8alloc"), [], [], 48),
                      (implode (lit "Opderef"), [], [], 48), (implode (lit "Opref"), [], [], 48),
                      (implode (lit "Opassign"), [], [], 48), (implode (lit "Opapp"), [], [], 48),
                      (implode (lit "Test"), [], [Tapp [] 45, Tapp [] 41], 48), (implode (lit "Ptreq"), [], [], 48),
                      (implode (lit "Polycompare"), [], [], 48), (implode (lit "Equality"), [], [], 48),
                      (implode (lit "Fromto"), [], [Tapp [] 41, Tapp [] 41], 48),
                      (implode (lit "Unsafeindextest"), [], [Tapp [] 45], 48),
                      (implode (lit "Unsafeindexarith"), [], [Tapp [] 43], 48),
                      (implode (lit "Arith"), [], [Tapp [] 43, Tapp [] 41], 48), (implode (lit "Forcethunk"), [], [], 47),
                      (implode (lit "Updatethunk"), [], [Tapp [] 46], 47),
                      (implode (lit "Allocthunk"), [], [Tapp [] 46], 47), (implode (lit "Notevaluated"), [], [], 46),
                      (implode (lit "Evaluated"), [], [], 46), (implode (lit "Altcompare"), [], [Tapp [] 44], 45),
                      (implode (lit "Compare"), [], [Tapp [] 44], 45), (implode (lit "Equal_1"), [], [], 45),
                      (implode (lit "Geq"), [], [], 44), (implode (lit "Leq"), [], [], 44),
                      (implode (lit "Gt"), [], [], 44), (implode (lit "Lt"), [], [], 44),
                      (implode (lit "Shift"), [], [Tapp [] 39], 43), (implode (lit "Fma"), [], [], 43),
                      (implode (lit "Sqrt"), [], [], 43), (implode (lit "Absolute"), [], [], 43),
                      (implode (lit "Not"), [], [], 43), (implode (lit "Or"), [], [], 43),
                      (implode (lit "Xor"), [], [], 43), (implode (lit "And"), [], [], 43),
                      (implode (lit "Neg"), [], [], 43), (implode (lit "Mod"), [], [Tapp [] 42], 43),
                      (implode (lit "Div_1"), [], [Tapp [] 42], 43), (implode (lit "Mul"), [], [], 43),
                      (implode (lit "Sub"), [], [], 43), (implode (lit "Add"), [], [], 43),
                      (implode (lit "Rounddown"), [], [], 42), (implode (lit "Towardszero"), [], [], 42),
                      (implode (lit "Float64t"), [], [], 41), (implode (lit "Wordt"), [], [Tapp [] 40], 41),
                      (implode (lit "Strt"), [], [], 41), (implode (lit "Chart"), [], [], 41),
                      (implode (lit "Intt"), [], [], 41), (implode (lit "Boolt"), [], [], 41),
                      (implode (lit "W64"), [], [], 40), (implode (lit "W8"), [], [], 40),
                      (implode (lit "Ror"), [], [], 39), (implode (lit "Asr"), [], [], 39),
                      (implode (lit "Lsr"), [], [], 39), (implode (lit "Lsl"), [], [], 39),
                      (implode (lit "Orelse"), [], [], 38), (implode (lit "Andalso"), [], [], 38),
                      (implode (lit "Ptannot"), [], [Tapp [] 37, Tapp [] 36], 37),
                      (implode (lit "Pas"), [], [Tapp [] 37, Tapp [] 8], 37),
                      (implode (lit "Pref"), [], [Tapp [] 37], 37),
                      (implode (lit "Pcon"), [], [Tapp [Tapp [Tapp [] 8, Tapp [] 8] 35] 15, Tapp [Tapp [] 37] 6], 37),
                      (implode (lit "Plit"), [], [Tapp [] 34], 37), (implode (lit "Pvar"), [], [Tapp [] 8], 37),
                      (implode (lit "Pany"), [], [], 37),
                      (implode (lit "Atapp"), [], [Tapp [Tapp [] 36] 6, Tapp [Tapp [] 8, Tapp [] 8] 35], 36),
                      (implode (lit "Attup"), [], [Tapp [Tapp [] 36] 6], 36),
                      (implode (lit "Atfun"), [], [Tapp [] 36, Tapp [] 36], 36),
                      (implode (lit "Atvar"), [], [Tapp [] 8], 36),
                      (implode (lit "Long"), [implode (lit "'m"), implode (lit "'n")],
                        [Tvar (implode (lit "'m")), Tapp [Tvar (implode (lit "'m")), Tvar (implode (lit "'n"))] 35], 35),
                      (implode (lit "Short"), [implode (lit "'m"), implode (lit "'n")], [Tvar (implode (lit "'n"))], 35),
                      (implode (lit "Float64"), [], [Tapp [] 11], 34), (implode (lit "Word64"), [], [Tapp [] 11], 34),
                      (implode (lit "Word8"), [], [Tapp [] 12], 34), (implode (lit "Strlit"), [], [Tapp [] 8], 34),
                      (implode (lit "Char"), [], [Tapp [] 2], 34), (implode (lit "Intlit"), [], [Tapp [] 5], 34)]
                    []),
                (implode (lit "SocketIO"),
                  «namespace».Bind
                    [(implode (lit "IllegalArgument"), [], [], 3), (implode (lit "SocketError"), [], [], 3)] []),
                (implode (lit "Sexp"),
                  «namespace».Bind
                    [(implode (lit "Grabline"), [], [Tapp [] 30], 30),
                      (implode (lit "Trees"), [], [Tapp [Tapp [] 30] 6], 30), (implode (lit "Str"), [], [Tapp [] 8], 30),
                      (implode (lit "Expr"), [], [Tapp [Tapp [] 29] 6], 29), (implode (lit "Atom"), [], [Tapp [] 8], 29)]
                    []),
                (implode (lit "TextIO"),
                  «namespace».Bind
                    [(implode (lit "IllegalArgument"), [], [], 3), (implode (lit "EndOfFile"), [], [], 3),
                      (implode (lit "InvalidFD"), [], [], 3), (implode (lit "BadFileName"), [], [], 3)]
                    []),
                (implode (lit "Marshalling"), «namespace».Bind [] []), (implode (lit "Double"), «namespace».Bind [] []),
                (implode (lit "CommandLine"), «namespace».Bind [] []),
                (implode (lit "Hashtable"), «namespace».Bind [] []), (implode (lit "Set"), «namespace».Bind [] []),
                (implode (lit "Map"), «namespace».Bind [] []), (implode (lit "Array"), «namespace».Bind [] []),
                (implode (lit "Word8Array"), «namespace».Bind [] []), (implode (lit "Word8"), «namespace».Bind [] []),
                (implode (lit "Word64"), «namespace».Bind [] []), (implode (lit "Char"), «namespace».Bind [] []),
                (implode (lit "Rat"), «namespace».Bind [] []),
                (implode (lit "PrettyPrinter"),
                  «namespace».Bind
                    [(implode (lit "Default_type"), [], [], 20),
                      (implode (lit "Pp_data"), [], [Tapp [] 1, Tapp [Tapp [] 8] 18], 19)]
                    []),
                (implode (lit "Int"), «namespace».Bind [] []), (implode (lit "Pair"), «namespace».Bind [] []),
                (implode (lit "Bool"), «namespace».Bind [] []),
                (implode (lit "String"), «namespace».Bind [] [(implode (lit "Fast"), «namespace».Bind [] [])]),
                (implode (lit "Vector"), «namespace».Bind [] []), (implode (lit "Alist"), «namespace».Bind [] []),
                (implode (lit "List"), «namespace».Bind [] []), (implode (lit "Option"), «namespace».Bind [] []),
                (implode (lit "Runtime"), «namespace».Bind [] [])],
          inf_t :=
            «namespace».Bind
              [(implode (lit "hol_type"), [], Tapp [] 54), (implode (lit "update"), [], Tapp [] 57),
                (implode (lit "thm"), [], Tapp [] 56), (implode (lit "term"), [], Tapp [] 55),
                (implode (lit "type"), [], Tapp [] 54),
                (implode (lit "set"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 24),
                (implode (lit "map"), [implode (lit "'a"), implode (lit "'b")],
                  Tapp [Tvar (implode (lit "'a")), Tvar (implode (lit "'b"))] 23),
                (implode (lit "map"), [implode (lit "'a"), implode (lit "'b")],
                  Tapp [Tvar (implode (lit "'a")), Tvar (implode (lit "'b"))] 23),
                (implode (lit "balanced_map"), [implode (lit "'k"), implode (lit "'w")],
                  Tapp [Tvar (implode (lit "'k")), Tvar (implode (lit "'w"))] 22),
                (implode (lit "byte_array"), [], Tapp [] 13), (implode (lit "byte"), [], Tapp [] 12),
                (implode (lit "rat"), [], Tapp [] 21),
                (implode (lit "app_list"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 18),
                (implode (lit "sum"), [implode (lit "'a"), implode (lit "'b")],
                  Tapp [Tvar (implode (lit "'a")), Tvar (implode (lit "'b"))] 17),
                (implode (lit "ordering"), [], Tapp [] 16),
                (implode (lit "option"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 15),
                (implode (lit "word8array"), [], Tapp [] 13), (implode (lit "word8"), [], Tapp [] 12),
                (implode (lit "word64"), [], Tapp [] 11),
                (implode (lit "vector"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 10),
                (implode (lit "unit"), [], Tapp [] 9), (implode (lit "string"), [], Tapp [] 8),
                (implode (lit "ref"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 7),
                (implode (lit "list"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 6),
                (implode (lit "int"), [], Tapp [] 5), (implode (lit "exn"), [], Tapp [] 3),
                (implode (lit "double"), [], Tapp [] 14), (implode (lit "char"), [], Tapp [] 2),
                (implode (lit "bool"), [], Tapp [] 1),
                (implode (lit "array"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 0)]
              [(implode (lit "Repl"), «namespace».Bind [] []), (implode (lit "Interrupt"), «namespace».Bind [] []),
                (implode (lit "Kernel"), «namespace».Bind [] []), (implode (lit "AstSexp"), «namespace».Bind [] []),
                (implode (lit "Ast"),
                  «namespace».Bind
                    [(implode (lit "dec"), [], Tapp [] 52), (implode (lit "exp"), [], Tapp [] 51),
                      (implode (lit "shape_assert"), [], Tapp [] 50), (implode (lit "locs"), [], Tapp [] 49),
                      (implode (lit "op"), [], Tapp [] 48), (implode (lit "thunk_op"), [], Tapp [] 47),
                      (implode (lit "thunk_mode"), [], Tapp [] 46), (implode (lit "test"), [], Tapp [] 45),
                      (implode (lit "opb"), [], Tapp [] 44), (implode (lit "arith"), [], Tapp [] 43),
                      (implode (lit "div_round"), [], Tapp [] 42), (implode (lit "prim_type"), [], Tapp [] 41),
                      (implode (lit "word_size"), [], Tapp [] 40), (implode (lit "shift"), [], Tapp [] 39),
                      (implode (lit "lop"), [], Tapp [] 38), (implode (lit "pat"), [], Tapp [] 37),
                      (implode (lit "ast_t"), [], Tapp [] 36),
                      (implode (lit "id"), [implode (lit "'m"), implode (lit "'n")],
                        Tapp [Tvar (implode (lit "'m")), Tvar (implode (lit "'n"))] 35),
                      (implode (lit "lit"), [], Tapp [] 34)]
                    []),
                (implode (lit "SocketIO"), «namespace».Bind [(implode (lit "socket"), [], Tapp [] 33)] []),
                (implode (lit "Sexp"),
                  «namespace».Bind [(implode (lit "str_tree"), [], Tapp [] 30), (implode (lit "sexp"), [], Tapp [] 29)]
                    []),
                (implode (lit "TextIO"),
                  «namespace».Bind
                    [(implode (lit "instream"), [], Tapp [] 28), (implode (lit "outstream"), [], Tapp [] 27),
                      (implode (lit "raw_instream"), [], Tapp [] 26)]
                    []),
                (implode (lit "Marshalling"), «namespace».Bind [] []),
                (implode (lit "Double"), «namespace».Bind [(implode (lit "double"), [], Tapp [] 14)] []),
                (implode (lit "CommandLine"), «namespace».Bind [] []),
                (implode (lit "Hashtable"),
                  «namespace».Bind
                    [(implode (lit "hashtable"), [implode (lit "'a"), implode (lit "'b")],
                        Tapp [Tvar (implode (lit "'a")), Tvar (implode (lit "'b"))] 25)]
                    []),
                (implode (lit "Set"),
                  «namespace».Bind [(implode (lit "set"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 24)] []),
                (implode (lit "Map"),
                  «namespace».Bind
                    [(implode (lit "map"), [implode (lit "'a"), implode (lit "'b")],
                        Tapp [Tvar (implode (lit "'a")), Tvar (implode (lit "'b"))] 23)]
                    []),
                (implode (lit "Array"),
                  «namespace».Bind [(implode (lit "array"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 0)]
                    []),
                (implode (lit "Word8Array"), «namespace».Bind [] []),
                (implode (lit "Word8"), «namespace».Bind [(implode (lit "word"), [], Tapp [] 12)] []),
                (implode (lit "Word64"), «namespace».Bind [(implode (lit "word"), [], Tapp [] 11)] []),
                (implode (lit "Char"), «namespace».Bind [(implode (lit "char"), [], Tapp [] 2)] []),
                (implode (lit "Rat"), «namespace».Bind [(implode (lit "rat"), [], Tapp [] 21)] []),
                (implode (lit "PrettyPrinter"),
                  «namespace».Bind
                    [(implode (lit "default_type"), [], Tapp [] 20), (implode (lit "pp_data"), [], Tapp [] 19)] []),
                (implode (lit "Int"), «namespace».Bind [(implode (lit "int"), [], Tapp [] 5)] []),
                (implode (lit "Pair"), «namespace».Bind [] []), (implode (lit "Bool"), «namespace».Bind [] []),
                (implode (lit "String"),
                  «namespace».Bind [(implode (lit "string"), [], Tapp [] 8)]
                    [(implode (lit "Fast"), «namespace».Bind [] [])]),
                (implode (lit "Vector"),
                  «namespace».Bind [(implode (lit "vector"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 10)]
                    []),
                (implode (lit "Alist"), «namespace».Bind [] []),
                (implode (lit "List"),
                  «namespace».Bind [(implode (lit "list"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 6)] []),
                (implode (lit "Option"),
                  «namespace».Bind [(implode (lit "option"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 15)]
                    []),
                (implode (lit "Runtime"), «namespace».Bind [(implode (lit "unit"), [], Tapp [] 9)] [])] },
        63) := by
  refine Prod.ext ?_ rfl
  show init_type_names (Prod.fst repl_prog_types) = _
  rw [init_eq _ (by exact (rfl : _))]
  exact (rfl : _)

#print axioms repl_init_types_eq

end Short
end repl_init_types
