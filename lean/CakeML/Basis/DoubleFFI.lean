import CakeML.Characteristic.CfFFIType
import CakeML.Characteristic.CfHeapsBase
import CakeML.Basis.DoubleProg
import CakeML.Prelude.BasisSizes

noncomputable section
open Classical
namespace DoubleFFI
open HOL mlstring cfHeapsBase
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}

/- HOL4: Datatype:
  doubleFuns = <|
    fromString : mlstring -> word64 option;
    toString : word64 -> mlstring;
    fromInt : num -> word64;
    toInt : word64 -> num;
    power : word64 -> word64 -> word64;
    ln : word64 -> word64;
    exp : word64 -> word64;
    floor : word64 -> word64;
  |>
End -/
structure doubleFuns where
  fromString : mlstring → Option word64
  toString : word64 → mlstring
  fromInt : Nat → word64
  toInt : word64 → Nat
  power : word64 → word64 → word64
  ln : word64 → word64
  exp : word64 → word64
  floor : word64 → word64
  deriving Nonempty
/- HOL4: ∀a0 a1 a2 a3 a4 a5 a6 a7. doubleFuns_size (doubleFuns a0 a1 a2 a3 a4 a5 a6 a7) = 1 -/
def doubleFuns_size (_ : doubleFuns) := 1
/- HOL4: ∀s. validArg s ⇔ strlen s > 0 ∧ ¬MEM #"\^@" (explode s) -/
def validArg (s : mlstring) := strlen s > 0 ∧ CHR 0 ∉ explode s
/- HOL4: (∀w. into_bytes 0 w = []) ∧ ∀n w. into_bytes (SUC n) w = w2w w::into_bytes n (w ⋙ 8) -/
def into_bytes : Nat → word α → List word8
  | 0,_ => []
  | n+1,w => w2w w :: into_bytes n (word_lsr w 8)
/- HOL4: ∀conf bytes doubleFns.
    ffi_fromString conf bytes doubleFns =
    if LENGTH bytes = 8 then
      case doubleFns.fromString (implode (MAP (CHR ∘ w2n) conf)) of
        NONE => NONE
      | SOME bs => SOME (FFIreturn (into_bytes 8 bs) doubleFns)
    else NONE -/
def ffi_fromString (conf xs : List word8) (d : doubleFuns) :=
  if xs.length = 8 then (d.fromString (implode (conf.map word8_to_char))).map fun w => FFIreturn (into_bytes 8 w) d
  else none
/- HOL4: ∀conf bytes doubleFns.
    ffi_toString conf bytes doubleFns =
    if LENGTH bytes = 256 then
      (let
         str = STRCAT (explode (doubleFns.toString (concat_word_list (TAKE 8 bytes)))) "\^@"
       in
         SOME (FFIreturn (MAP (n2w ∘ ORD) str ++ DROP (STRLEN str) bytes) doubleFns))
    else NONE -/
def ffi_toString (_ xs : List word8) (d : doubleFuns) :=
  if xs.length = 256 then
    let s := explode (d.toString (concat_word_list (xs.take 8))) ++ [CHR 0]
    some (FFIreturn (s.map char_to_word8 ++ xs.drop s.length) d)
  else none
/- HOL4: ∀conf bytes doubleFns. ffi_toInt conf bytes doubleFns = NONE -/
def ffi_toInt (_ _ : List word8) (_ : α) : Option (ffi_result doubleFuns) := none
/- HOL4: ∀conf bytes doubleFns. ffi_fromInt conf bytes doubleFns = NONE -/
def ffi_fromInt (_ _ : List word8) (_ : α) : Option (ffi_result doubleFuns) := none
/- HOL4: ∀conf bytes doubleFns. ffi_ln conf bytes doubleFns = NONE -/
def ffi_ln (_ _ : List word8) (_ : α) : Option (ffi_result doubleFuns) := none
/- HOL4: ∀conf bytes doubleFns. ffi_exp conf bytes doubleFns = NONE -/
def ffi_exp (_ _ : List word8) (_ : α) : Option (ffi_result doubleFuns) := none
/- HOL4: ∀conf bytes doubleFns. ffi_floor conf bytes doubleFns = NONE -/
def ffi_floor (_ _ : List word8) (_ : α) : Option (ffi_result doubleFuns) := none
/- HOL4: ∀conf bytes doubleFns. ffi_pow conf bytes doubleFns = NONE -/
def ffi_pow (_ _ : List word8) (_ : α) : Option (ffi_result doubleFuns) := none
/- HOL4: ∀n. dest_iNum (iNum n) = n -/
def dest_iNum : cfFFIType.ffi_inner → Nat
  | .iNum n => n
  | x => Classical.choice (inferInstance : Nonempty (cfFFIType.ffi_inner → Nat)) x
/- HOL4: ∀doubleFns.
    encode doubleFns =
    FOLDL Cons
      (Fun
         (λx'.
            case doubleFns.fromString (dest_iStr x') of
              NONE => Cons (Num 0) (Num 0)
            | SOME x => Cons (Num 1) (Num (w2n x + 1))))
      [Fun (λx. Str (doubleFns.toString (n2w (dest_iNum x)))); Fun (λx. Num (w2n (doubleFns.fromInt (dest_iNum x))));
       Fun (λx. Num (doubleFns.toInt (n2w (dest_iNum x))));
       Fun (λx. Fun (λy. Num (w2n (doubleFns.power (n2w (dest_iNum x)) (n2w (dest_iNum y))))));
       Fun (λx. Num (w2n (doubleFns.ln (n2w (dest_iNum x))))); Fun (λx. Num (w2n (doubleFns.exp (n2w (dest_iNum x)))));
       Fun (λx. Num (w2n (doubleFns.floor (n2w (dest_iNum x)))))] -/
def encode (d : doubleFuns) :=
  let w := fun x => (n2w (dest_iNum x) : word64)
  let num := cfFFIType.Num
  let fn := cfFFIType.Fun
  let cons := cfFFIType.Cons
  let start := fn fun x => match d.fromString (cfFFIType.dest_iStr x) with
    | none => cons (num 0) (num 0)
    | some y => cons (num 1) (num (w2n y + 1))
  [fn (fun x => cfFFIType.Str (d.toString (w x))),fn (fun x => num (w2n (d.fromInt (dest_iNum x)))),
    fn (fun x => num (d.toInt (w x))),fn (fun x => fn (fun y => num (w2n (d.power (w x) (w y))))),
    fn (fun x => num (w2n (d.ln (w x)))), fn (fun x => num (w2n (d.exp (w x)))),fn (fun x => num (w2n (d.floor (w x))))].foldl cons start
/- HOL4: ?decode. !d. decode (encode d) = SOME d -/
def decode := Classical.epsilon fun f : cfFFIType.ffi → Option doubleFuns => ∀ d, f (encode d) = some d
/- HOL4: double_ffi_part =
  (encode,decode,
   [(«double_fromString»,ffi_fromString); («double_toString»,ffi_toString); («double_fromInt»,ffi_fromInt);
    («double_toInt»,ffi_toInt); («double_pow»,ffi_pow); («double_exp»,ffi_exp); («double_ln»,ffi_ln);
    («double_floor»,ffi_floor)]) -/
def double_ffi_part := (encode,decode,[(mlit "double_fromString",ffi_fromString),(mlit "double_toString",ffi_toString),(mlit "double_fromInt",ffi_fromInt),(mlit "double_toInt",ffi_toInt),(mlit "double_pow",ffi_pow),(mlit "double_exp",ffi_exp),(mlit "double_ln",ffi_ln),(mlit "double_floor",ffi_floor)])
/- HOL4: ∀f7 f f0 f1 f2 f3 f4 f5 f6.
    doubleFuns f f0 f1 f2 f3 f4 f5 f6 with fromString updated_by f7 = doubleFuns (f7 f) f0 f1 f2 f3 f4 f5 f6 -/
def doubleFuns.fromString_fupd (g : (mlstring → Option word64) → mlstring → Option word64) (s : doubleFuns) : doubleFuns := {s with fromString := g s.fromString}
/- HOL4: ∀f7 f f0 f1 f2 f3 f4 f5 f6.
    doubleFuns f f0 f1 f2 f3 f4 f5 f6 with toString updated_by f7 = doubleFuns f (f7 f0) f1 f2 f3 f4 f5 f6 -/
def doubleFuns.toString_fupd (g : (word64 → mlstring) → word64 → mlstring) (s : doubleFuns) : doubleFuns := {s with toString := g s.toString}
/- HOL4: ∀f7 f f0 f1 f2 f3 f4 f5 f6.
    doubleFuns f f0 f1 f2 f3 f4 f5 f6 with fromInt updated_by f7 = doubleFuns f f0 (f7 f1) f2 f3 f4 f5 f6 -/
def doubleFuns.fromInt_fupd (g : (Nat → word64) → Nat → word64) (s : doubleFuns) : doubleFuns := {s with fromInt := g s.fromInt}
/- HOL4: ∀f7 f f0 f1 f2 f3 f4 f5 f6.
    doubleFuns f f0 f1 f2 f3 f4 f5 f6 with toInt updated_by f7 = doubleFuns f f0 f1 (f7 f2) f3 f4 f5 f6 -/
def doubleFuns.toInt_fupd (g : (word64 → Nat) → word64 → Nat) (s : doubleFuns) : doubleFuns := {s with toInt := g s.toInt}
/- HOL4: ∀f7 f f0 f1 f2 f3 f4 f5 f6.
    doubleFuns f f0 f1 f2 f3 f4 f5 f6 with power updated_by f7 = doubleFuns f f0 f1 f2 (f7 f3) f4 f5 f6 -/
def doubleFuns.power_fupd (g : (word64 → word64 → word64) → word64 → word64 → word64) (s : doubleFuns) : doubleFuns := {s with power := g s.power}
/- HOL4: ∀f7 f f0 f1 f2 f3 f4 f5 f6.
    doubleFuns f f0 f1 f2 f3 f4 f5 f6 with ln updated_by f7 = doubleFuns f f0 f1 f2 f3 (f7 f4) f5 f6 -/
def doubleFuns.ln_fupd (g : (word64 → word64) → word64 → word64) (s : doubleFuns) : doubleFuns := {s with ln := g s.ln}
/- HOL4: ∀f7 f f0 f1 f2 f3 f4 f5 f6.
    doubleFuns f f0 f1 f2 f3 f4 f5 f6 with exp updated_by f7 = doubleFuns f f0 f1 f2 f3 f4 (f7 f5) f6 -/
def doubleFuns.exp_fupd (g : (word64 → word64) → word64 → word64) (s : doubleFuns) : doubleFuns := {s with exp := g s.exp}
/- HOL4: ∀f7 f f0 f1 f2 f3 f4 f5 f6.
    doubleFuns f f0 f1 f2 f3 f4 f5 f6 with floor updated_by f7 = doubleFuns f f0 f1 f2 f3 f4 f5 (f7 f6) -/
def doubleFuns.floor_fupd (g : (word64 → word64) → word64 → word64) (s : doubleFuns) : doubleFuns := {s with floor := g s.floor}
/- HOL4: ∀a0 a1 a2 a3 a4 a5 a6 a7 f. doubleFuns_CASE (doubleFuns a0 a1 a2 a3 a4 a5 a6 a7) f = f a0 a1 a2 a3 a4 a5 a6 a7 -/
def doubleFuns_CASE {ρ : Type} (z : doubleFuns) (h0 : (mlstring → Option word64) → (word64 → mlstring) → (Nat → word64) → (word64 → Nat) → (word64 → word64 → word64) → (word64 → word64) → (word64 → word64) → (word64 → word64) → ρ) : ρ :=
  match z with
  | .mk x0 x1 x2 x3 x4 x5 x6 x7 => h0 x0 x1 x2 x3 x4 x5 x6 x7
/- HOL4: (∀a. doubleFuns_ABS (doubleFuns_REP a) = a) ∧ ∀r. (λx. T) r ⇔ doubleFuns_REP (doubleFuns_ABS r) = r -/
private structure doubleFunsBij where
  abs : ((mlstring → Option word64) × (word64 → mlstring) × (Nat → word64) × (word64 → Nat) × (word64 → word64 → word64) × (word64 → word64) × (word64 → word64) × (word64 → word64)) → doubleFuns
  rep : doubleFuns → ((mlstring → Option word64) × (word64 → mlstring) × (Nat → word64) × (word64 → Nat) × (word64 → word64 → word64) × (word64 → word64) × (word64 → word64) × (word64 → word64))
  left : ∀ x, abs (rep x) = x
  right : ∀ y, rep (abs y) = y
private def doubleFunsFrom : ((mlstring → Option word64) × (word64 → mlstring) × (Nat → word64) × (word64 → Nat) × (word64 → word64 → word64) × (word64 → word64) × (word64 → word64) × (word64 → word64)) → doubleFuns
  | (x0,x1,x2,x3,x4,x5,x6,x7) => .mk x0 x1 x2 x3 x4 x5 x6 x7
private def doubleFunsTo : doubleFuns → ((mlstring → Option word64) × (word64 → mlstring) × (Nat → word64) × (word64 → Nat) × (word64 → word64 → word64) × (word64 → word64) × (word64 → word64) × (word64 → word64))
  | .mk x0 x1 x2 x3 x4 x5 x6 x7 => (x0,x1,x2,x3,x4,x5,x6,x7)
private def doubleFunsChoice : doubleFunsBij  :=
  Classical.choice ⟨⟨doubleFunsFrom, doubleFunsTo, by intro x; cases x <;> rfl, by
    intro y
    repeat' first | rfl | cases ‹_ ⊕ _› | cases ‹_ × _›
  ⟩⟩
/- HOL4: (∀a. doubleFuns_ABS (doubleFuns_REP a) = a) ∧ ∀r. (λx. T) r ⇔ doubleFuns_REP (doubleFuns_ABS r) = r -/
def doubleFuns_ABS := (doubleFunsChoice ).abs
/- HOL4: (∀a. doubleFuns_ABS (doubleFuns_REP a) = a) ∧ ∀r. (λx. T) r ⇔ doubleFuns_REP (doubleFuns_ABS r) = r -/
def doubleFuns_REP := (doubleFunsChoice ).rep
/- HOL4: doubleFuns_CONS = doubleFuns_ABS -/
/- HOL4: doubleFuns_CONS = doubleFuns_ABS -/
def doubleFuns_CONS := (doubleFunsChoice ).abs

/- HOL4: !x y. encode x = encode y <=> x = y -/
theorem encode_11 : ∀ x y, encode x = encode y ↔ x = y := by
  intro a b
  constructor
  · intro h
    have wr (w : word64) : (n2w (dest_iNum (.iNum (w2n w))) : word64) = w := by
      simp [dest_iNum,n2w,w2n]
    simp only [encode,List.foldl,cfFFIType.Cons_11,cfFFIType.Fun_11] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩ := h
    have e0 : a.fromString = b.fromString := by
      funext x
      have e := congrFun h0 (.iStr x)
      simp only [cfFFIType.dest_iStr] at e
      cases ha : a.fromString x <;> cases hb : b.fromString x <;>
        simp [ha,hb,cfFFIType.Cons_11,cfFFIType.Num_11,w2n,BitVec.toNat_inj] at e ⊢ <;> assumption
    have e1 : a.toString = b.toString := by
      funext x
      simpa only [wr,cfFFIType.Str_11] using congrFun h1 (.iNum (w2n x))
    have e2 : a.fromInt = b.fromInt := by
      funext x
      apply BitVec.eq_of_toNat_eq
      exact (cfFFIType.Num_11 _ _).mp (congrFun h2 (.iNum x))
    have e3 : a.toInt = b.toInt := by
      funext x
      simpa only [wr,cfFFIType.Num_11] using congrFun h3 (.iNum (w2n x))
    have e4 : a.power = b.power := by
      funext x y
      have g := congrFun h4 (.iNum (w2n x))
      simp only [wr,cfFFIType.Fun_11] at g
      simpa only [wr,cfFFIType.Num_11,w2n,BitVec.toNat_inj] using congrFun g (.iNum (w2n y))
    have e5 : a.ln = b.ln := by
      funext x
      simpa only [wr,cfFFIType.Num_11,w2n,BitVec.toNat_inj] using congrFun h5 (.iNum (w2n x))
    have e6 : a.exp = b.exp := by
      funext x
      simpa only [wr,cfFFIType.Num_11,w2n,BitVec.toNat_inj] using congrFun h6 (.iNum (w2n x))
    have e7 : a.floor = b.floor := by
      funext x
      simpa only [wr,cfFFIType.Num_11,w2n,BitVec.toNat_inj] using congrFun h7 (.iNum (w2n x))
    cases a; cases b
    simp_all only [doubleFuns.mk.injEq, and_self]
  · exact congrArg encode

/- HOL4: ?decode. !cls. decode (encode cls) = SOME cls -/
theorem encode_decode_exists :
    ∃ decode : cfFFIType.ffi → Option doubleFuns, ∀ cls, decode (encode cls) = some cls := by
  refine ⟨fun x => if h : ∃ y, encode y = x then some h.choose else none, ?_⟩
  intro x
  have h : ∃ y, encode y = encode x := ⟨x,rfl⟩
  simp only [dif_pos h, (encode_11 _ _).mp h.choose_spec]

end DoubleFFI
