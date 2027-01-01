/-! `basis_defProg$basis_po`, which HOL4 introduces together with the translated value `basis_v` and which the state after `basis_defProg` contains.

HOL4 saves no equation for it. The theorem that HOL4 saves about the code of `basis_defProg` says that this code runs from a state with an arbitrary
pointer-equality oracle `po` to a state with the oracle `basis_po po`. Top-level code never changes the oracle (`ml_prog.Decls_preserves_oracle`), so the
identity is the only possible value. -/
namespace basis_defProg
/- HOL4: basis_po, without a saved equation; the theorem about the theory's code that HOL4 saves allows only the identity -/
def basis_po (po : Nat → Nat → Prop) : Nat → Nat → Prop := po
end basis_defProg
