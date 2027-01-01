import FlowTypedArrayPropertyLocate

/-!
The expected value can be omitted in verifyProperty. If supplied,
the operand is evaluated in the post-setup store before comparing any
field. The accessor form requests exactly the two attributes it names.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedArrayPropertyComposition
open Objects Flow.Linear TypedArrayProperties BuiltinProbe
open TypedArrayBrands (Store V Ref)
open TypedArrayBrandComposition (resolveRef reference_eq)
open DataViewFlow (Trace)
variable {h t u : Store} {p : Place} {e : Expectation} {pr : TypedArrayProperties.Program}
  {xs ys : List Setup} {strict : Bool}


def expected (c : Claims) : Code Store Expectation :=
  let value : Code Store (Option V) :=
    match c.value with
    | none => .done none
    | some arg => (operand arg).bind fun actual => .done (some actual)
  value.bind fun v => .done (.data v c.writable c.enumerable c.configurable)

theorem expected_eq (c : Claims) (h : Store) :
    effect (expected c) h = do return (← c.expected h,h) := by
  rw [expected,Claims.expected]
  cases c.value with
  | none => rfl
  | some arg =>
    dsimp only
    rw [Flow.Linear.sequence,Flow.Linear.sequence,operand_eq]
    cases arg.eval h <;> rfl

def claim : Request → Code Store Expectation
  | .data _ c => expected c
  | .accessors .. => .done .hiddenConfigurable

theorem claim_eq (request : Request) (h : Store) :
    effect (claim request) h = do return (← request.expectation h,h) := by
  cases request with
  | data a c => exact expected_eq c h
  | accessors => rfl

def verify (p : Place) (e : Expectation) : Code Store (Place × Expectation) :=
  insist p.cell.allowed (insist (agrees e p.cell.descriptor) (.done (p,e)))

theorem verify_eq (p : Place) (e : Expectation) (h : Store) :
    effect (verify p e) h = do
      guard (p.cell.allowed && agrees e p.cell.descriptor)
      return ((p,e),h) := by
  rw [verify]
  cases p.cell.allowed <;> cases agrees e p.cell.descriptor <;> rfl

end JsProof.Test262.TypedArrayPropertyComposition
