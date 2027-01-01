import CakeML.Compiler.Bootstrap.Compilation.Arm8.Proofs.Arm8ReplProofDefs
/-!
A program that proves `EVERY safe_dec ds` for a long literal list `ds` of declarations (`Arm8ReplProofBase` uses it for the compiler's ARMv8 program).
`ds` has 43 million term nodes as a tree, but it is built from about 9,500 named parts. `walk` proves one theorem for each part with the lemmas below, and the kernel checks each of them.
-/
open Lean Meta Elab
open HOL ast
open candle_kernel_vals (kernel_ctors kernel_ffi)
open candle_prover_inv (safe_exp safe_dec)
open ast_extras (every_exp every_dec)
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
namespace Aux.Arm8Safe

def codes : mlstring.mlstring → List Nat | .implode s => s.map ORD
/-- The names of the kernel's constructors as character codes, written out so that the kernel decodes them once. -/
def names : List (List Nat) := [[84, 121, 97, 112, 112], [84, 121, 118, 97, 114], [65, 98, 115], [67, 111, 109, 98], [67, 111, 110, 115, 116], [86, 97, 114], [83, 101, 113, 117, 101, 110, 116]]
theorem names_ok : names = [codes (mlstring.mlit "Tyapp"), codes (mlstring.mlit "Tyvar"), codes (mlstring.mlit "Abs"), codes (mlstring.mlit "Comb"), codes (mlstring.mlit "Const"), codes (mlstring.mlit "Var"), codes (mlstring.mlit "Sequent")] := by decide +kernel
def ctorC (l : List Nat) : Bool := !(names.any fun m => l == m)

theorem ctor_ok (i : «namespace».id mlstring.mlstring mlstring.mlstring) (h : ctorC (codes («namespace».id_to_n i)) = true) : ¬IN («namespace».id_to_n i) kernel_ctors := by
  intro hc
  have : «namespace».id_to_n i = mlstring.mlit "Tyapp" ∨ «namespace».id_to_n i = mlstring.mlit "Tyvar" ∨ «namespace».id_to_n i = mlstring.mlit "Abs" ∨ «namespace».id_to_n i = mlstring.mlit "Comb" ∨ «namespace».id_to_n i = mlstring.mlit "Const" ∨ «namespace».id_to_n i = mlstring.mlit "Var" ∨ «namespace».id_to_n i = mlstring.mlit "Sequent" := by
    simp only [kernel_ctors, IN, UNION, INSERT, EMPTY, or_false] at hc
    unfold mlstring.mlit
    simp only [IN, UNION, INSERT, EMPTY, or_false, or_assoc] at hc ⊢
    exact hc
  rcases this with e | e | e | e | e | e | e <;> rw [e] at h <;> simp [ctorC, names_ok] at h

theorem ffi_ok (n : mlstring.mlstring) (h : (codes n == codes (mlstring.mlit "kernel_ffi")) = false) : ¬FFI n = FFI kernel_ffi := by
  intro e; injection e with e; rw [e] at h; simp [kernel_ffi, mlstring.mlit] at h

abbrev S := safe_exp
abbrev SL (l : List exp) := EVERY safe_exp l
abbrev SP (l : List (pat × exp)) := EVERY safe_exp (MAP Prod.snd l)
abbrev SF (l : List (mlstring.mlstring × mlstring.mlstring × exp)) := EVERY safe_exp (MAP ((Prod.snd : mlstring.mlstring × exp → exp) ∘ Prod.snd) l)
abbrev D := safe_dec
abbrev DL (l : List dec) := EVERY safe_dec l
theorem SL_nil : SL [] := trivial
theorem SL_cons (a l) (h : S a) (t : SL l) : SL (a :: l) := ⟨h, t⟩
theorem SP_nil : SP [] := trivial
theorem SP_cons (p a l) (h : S a) (t : SP l) : SP ((p, a) :: l) := ⟨h, t⟩
theorem SF_nil : SF [] := trivial
theorem SF_cons (f x a l) (h : S a) (t : SF l) : SF ((f, x, a) :: l) := ⟨h, t⟩
theorem DL_append (a b : List dec) (h : DL a) (t : DL b) : DL (a ++ b) := by
  induction a with
  | nil => exact t
  | cons x a ih => exact ⟨h.1, ih h.2⟩
theorem DL_nil : DL [] := trivial
theorem DL_cons (a l) (h : D a) (t : DL l) : DL (a :: l) := ⟨h, t⟩
local macro "go" : tactic => `(tactic| (simp only [S, SL, SP, SF, safe_exp, ast_extras.every_exp, true_and, reduceCtorEq, not_false_eq_true, false_imp_iff, implies_true, forall_const, Option.some.injEq] at *))
theorem Raise_ (e) (h : S e) : S (Raise e) := by go; exact h
theorem Handle_ (e p) (h : S e) (h2 : SP p) : S (Handle e p) := by go; exact ⟨h, h2⟩
theorem Lit_ (l) : S (Lit l) := by go
theorem ConN (es) (h : SL es) : S (Con none es) := by go; exact h
theorem ConS (i es) (hi : ctorC (codes («namespace».id_to_n i)) = true) (h : SL es) : S (Con (some i) es) := by
  go; exact ⟨fun j e => e ▸ ctor_ok i hi, h⟩
theorem Ident_ (l) : S (Ident l) := by go
theorem Fun_ (n e) (h : S e) : S (Fun n e) := by go; exact h
theorem AppF (n es) (hn : (codes n == codes (mlstring.mlit "kernel_ffi")) = false) (h : SL es) : S (App (FFI n) es) := by
  go; exact ⟨ffi_ok n hn, h⟩
def notFFI : op → Bool | FFI _ => false | _ => true
theorem App_ (o es) (ho : notFFI o = true) (h : SL es) : S (App o es) := by
  go; exact ⟨fun e => by rw [e] at ho; exact Bool.noConfusion ho, h⟩
theorem Log_ (l a b) (h : S a) (h2 : S b) : S (Log l a b) := by go; exact ⟨h, h2⟩
theorem If_ (a b c) (h : S a) (h2 : S b) (h3 : S c) : S (If a b c) := by go; exact ⟨h, h2, h3⟩
theorem Mat_ (e p) (h : S e) (h2 : SP p) : S (Mat e p) := by go; exact ⟨h, h2⟩
theorem Let_ (n a b) (h : S a) (h2 : S b) : S (Let n a b) := by go; exact ⟨h, h2⟩
theorem Letrec_ (f e) (h2 : SF f) (h : S e) : S (Letrec f e) := by go; exact ⟨h, h2⟩
theorem Tannot_ (e t) (h : S e) : S (Tannot e t) := by go; exact h
theorem Lannot_ (e t) (h : S e) : S (Lannot e t) := by go; exact h
theorem Open_ (p e) (h : S e) : S (Open p e) := by go; exact h
theorem Assert_ (e t) (h : S e) : S (Assert e t) := by go; exact h
local macro "god" : tactic => `(tactic| (simp only [D, DL, safe_dec, ast_extras.every_dec, true_and] at *))
theorem Dlet_ (l p e) (h : S e) : D (Dlet l p e) := by god; exact h
theorem Dletrec_ (l f) (h : SF f) : D (Dletrec l f) := by god; exact h
theorem Dtype_ (l t) : D (Dtype l t) := by god
theorem Dtabbrev_ (l a b c) : D (Dtabbrev l a b c) := by god
theorem Dexn_ (l a b) : D (Dexn l a b) := by god
theorem Dmod_ (n ds) (h : DL ds) : D (Dmod n ds) := by god; exact h
theorem Dlocal_ (a b) (h : DL a) (h2 : DL b) : D (Dlocal a b) := by god; exact ⟨h, h2⟩
theorem Denv_ (l) : D (Denv l) := by god
theorem Dopen_ (l m) : D (Dopen l m) := by god

/-- Adds a declaration after the kernel's full check. Lean's `addDecl` does the same check, but its bookkeeping took up to two seconds for each of the 9,487 parts. -/
def kernelAdd (d : Declaration) : MetaM Unit := do
  match (← getEnv).addDeclCore 0 d none with
  | .ok env => setEnv env
  | .error _ => throwError "the kernel refuses {d.getNames}"

/-- The elements of a list that Lean stored in pieces (`have y := ...; a :: b :: y`), each with its type, and the empty list at its end. -/
partial def listElems (e : Expr) (acc : Array (Expr × Expr)) : Array (Expr × Expr) × Expr :=
  match e with
  | .letE _ _ v b _ => listElems (b.instantiate1 v) acc
  | .mdata _ b => listElems b acc
  | _ => if e.isAppOfArity ``List.cons 3 then listElems e.appArg! (acc.push (e.appFn!.appFn!.appArg!, e.appFn!.appArg!)) else (acc, e)

/-- Walks through a closed list of declarations and builds the proof that it is safe. Each named part of the program gets one theorem, so a part that occurs often is checked once. -/
partial def walk (e : Expr) (ty : Name) : StateRefT (Std.HashMap (Expr × Name) Name) MetaM Expr := do
  if e.isLet then
    let (xs, nil) := listElems e #[]
    return ← walk (xs.foldr (fun x t => mkApp3 (mkConst ``List.cons [0]) x.1 x.2 t) nil) ty
  if e.isMData || e.isHeadBetaTarget then return ← walk (match e with | .mdata _ b => b | e => e.headBeta) ty
  let P := `Aux.Arm8Safe
  let rfl' := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) 
  let f := e.getAppFn; let a := e.getAppArgs
  let .const n _ := f | throwError "not a constructor"
  let c (l : Name) (xs : Array Expr) := mkAppN (mkConst (P ++ l)) xs
  let some ci := (← getEnv).find? n | throwError "unknown {n}"
  if let .defnInfo d := ci then
    if a.size != 0 then return ← walk (d.value.beta a) ty
    if let some t := (← get)[(mkConst n, ty)]? then return mkConst t
    let pr ← walk d.value ty
    let t := P ++ `part ++ ty ++ n.componentsRev.head!
    kernelAdd <| .thmDecl { name := t, levelParams := [], type := mkApp (mkConst (P ++ ty)) (mkConst n), value := pr }
    modify (·.insert (mkConst n, ty) t)
    return mkConst t
  match n with
  | ``List.nil => return c (ty.appendAfter "_nil") #[]
  | ``List.cons =>
    let h := a[1]!; let t := a[2]!
    let pt ← walk t ty
    match ty with
    | `SL => return c `SL_cons #[h, t, ← walk h `S, pt]
    | `DL => return c `DL_cons #[h, t, ← walk h `D, pt]
    | `SP => let x := h.getAppArgs; return c `SP_cons #[x[2]!, x[3]!, t, ← walk x[3]! `S, pt]
    | _ => let x := h.getAppArgs; let y := x[3]!.getAppArgs; return c `SF_cons #[x[2]!, y[2]!, y[3]!, t, ← walk y[3]! `S, pt]
  | ``Raise => return c `Raise_ #[a[0]!, ← walk a[0]! `S]
  | ``Handle => return c `Handle_ #[a[0]!, a[1]!, ← walk a[0]! `S, ← walk a[1]! `SP]
  | ``Lit => return c `Lit_ a
  | ``Con =>
    let p ← walk a[1]! `SL
    if a[0]!.isAppOf ``Option.none then return c `ConN #[a[1]!, p]
    let i := a[0]!.appArg!
    let key := i
    let t ← match (← get)[(key, `name)]? with
      | some t => pure t
      | none =>
        let t := P ++ `name ++ Name.mkSimple s!"n{(← get).size}"
        let idn := mkApp3 (mkConst ``«namespace».id_to_n) (mkConst ``mlstring.mlstring) (mkConst ``mlstring.mlstring) i
        let lhs := mkApp (mkConst (P ++ `ctorC)) (mkApp (mkConst (P ++ `codes)) idn)
        let tt := mkConst ``true
        kernelAdd <| .thmDecl { name := t, levelParams := [], type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) lhs tt, value := rfl' tt }
        modify (·.insert (key, `name) t)
        pure t
    return c `ConS #[i, a[1]!, mkConst t, p]
  | ``ast.exp.Ident => return c `Ident_ a
  | ``Fun => return c `Fun_ #[a[0]!, a[1]!, ← walk a[1]! `S]
  | ``App =>
    let p ← walk a[1]! `SL
    if a[0]!.isAppOf ``FFI then return c `AppF #[a[0]!.appArg!, a[1]!, rfl' (mkConst ``false), p]
    return c `App_ #[a[0]!, a[1]!, rfl' (mkConst ``true), p]
  | ``Log => return c `Log_ #[a[0]!, a[1]!, a[2]!, ← walk a[1]! `S, ← walk a[2]! `S]
  | ``If => return c `If_ #[a[0]!, a[1]!, a[2]!, ← walk a[0]! `S, ← walk a[1]! `S, ← walk a[2]! `S]
  | ``Mat => return c `Mat_ #[a[0]!, a[1]!, ← walk a[0]! `S, ← walk a[1]! `SP]
  | ``Let => return c `Let_ #[a[0]!, a[1]!, a[2]!, ← walk a[1]! `S, ← walk a[2]! `S]
  | ``Letrec => return c `Letrec_ #[a[0]!, a[1]!, ← walk a[0]! `SF, ← walk a[1]! `S]
  | ``Tannot => return c `Tannot_ #[a[0]!, a[1]!, ← walk a[0]! `S]
  | ``Lannot => return c `Lannot_ #[a[0]!, a[1]!, ← walk a[0]! `S]
  | ``Open => return c `Open_ #[a[0]!, a[1]!, ← walk a[1]! `S]
  | ``Assert => return c `Assert_ #[a[0]!, a[1]!, ← walk a[0]! `S]
  | ``Dlet => return c `Dlet_ #[a[0]!, a[1]!, a[2]!, ← walk a[2]! `S]
  | ``Dletrec => return c `Dletrec_ #[a[0]!, a[1]!, ← walk a[1]! `SF]
  | ``Dtype => return c `Dtype_ a
  | ``Dtabbrev => return c `Dtabbrev_ a
  | ``Dexn => return c `Dexn_ a
  | ``Dmod => return c `Dmod_ #[a[0]!, a[1]!, ← walk a[1]! `DL]
  | ``Dlocal => return c `Dlocal_ #[a[0]!, a[1]!, ← walk a[0]! `DL, ← walk a[1]! `DL]
  | ``Denv => return c `Denv_ a
  | ``Dopen => return c `Dopen_ a
  | _ => throwError "unexpected {n}"

elab "safe_parts " id:ident : command => Command.liftTermElabM do
  let n ← realizeGlobalConstNoOverload id
  let some (.defnInfo d) := (← getEnv).find? n | throwError "not a definition"
  let (xs, nil) := listElems d.value #[]
  let ((), m) ← (do for x in xs do discard <| walk x.2 `D : StateRefT (Std.HashMap (Expr × Name) Name) MetaM Unit).run {}
  -- the list in pieces of 32, so that no single check is long
  let P := `Aux.Arm8Safe
  let k := (xs.size + 31) / 32
  let mk (ys : Array (Expr × Expr)) (t : Expr) := ys.foldr (fun x t => mkApp3 (mkConst ``List.cons [0]) x.1 x.2 t) t
  for i in [0:k] do
    let ys := xs.extract (32*i) (32*i+32)
    let (pr, _) ← (walk (mk ys nil) `DL).run m
    let t := P ++ `piece ++ Name.mkSimple s!"p{i}"
    kernelAdd <| .defnDecl { name := P ++ `list ++ Name.mkSimple s!"l{i}", levelParams := [], type := mkApp (mkConst ``List [0]) (mkConst ``dec), value := mk ys nil, hints := .abbrev, safety := .safe }
    kernelAdd <| .thmDecl { name := t, levelParams := [], type := mkApp (mkConst (P ++ `DL)) (mkConst (P ++ `list ++ Name.mkSimple s!"l{i}")), value := pr }
  logInfo m!"{m.size} parts, {k} pieces of {xs.size} declarations"
end Aux.Arm8Safe
