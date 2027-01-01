import FlowTypedArrayPropertyClaim

/-!
Resolve the receiver and all expected fields from the initial store.
The returned pair drives the property-helper continuation. Nothing in
the input fixes that pair or supplies the Checked proof.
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


def readProgram (pr : TypedArrayProperties.Program) : Code Store (Place × Expectation) :=
  (prelude pr.setup).bind fun _ =>
  (resolve pr.final).bind fun p =>
  (claim pr.final).bind fun e =>
  verify p e

theorem readProgram_eq (pr : TypedArrayProperties.Program) :
    effect (readProgram pr) {} = (run pr).map (fun out => (out.2,out.1)) := by
  rw [readProgram,resume,prelude_eq,run]
  cases setup {} pr.setup with
  | none => rfl
  | some h =>
    dsimp only [Bind.bind,Option.bind]
    rw [Flow.Linear.sequence,resolve_eq]
    cases pr.final.place h with
    | none => rfl
    | some p =>
      dsimp only [Bind.bind,pure,Option.bind]
      rw [Flow.Linear.sequence,claim_eq]
      cases pr.final.expectation h with
      | none => rfl
      | some e =>
        dsimp only [Bind.bind,pure,Option.bind]
        rw [verify_eq]
        cases p.cell.allowed <;> cases agrees e p.cell.descriptor <;> rfl

theorem checked_iff :
    Trace (readProgram pr) {} (p,e) h ↔ Checked pr h p e := by
  rw [Trace,trace_iff,readProgram_eq,← evaluated_iff]
  cases run pr with
  | none => exact ⟨(fun r => nomatch r),fun r => nomatch r⟩
  | some pair =>
    obtain ⟨mid,q,b⟩ := pair
    constructor <;> intro done <;> cases done <;> rfl

theorem checks_iff :
    check pr = true ↔ ∃ h p e, Trace (readProgram pr) {} (p,e) h := by
  rw [verified_iff]
  exact exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => checked_iff.symm

end JsProof.Test262.TypedArrayPropertyComposition
