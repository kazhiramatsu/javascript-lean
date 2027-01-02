import FlowClassHomeJoin

/-! Reconstruct the evaluator from a successful invocation at every fresh-symbol identity. Error-method origins are resolved independently of expected outcomes. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringMethod.HomeFlow
open Objects
open StringHome
open Values (Datum Text)
open PrimitiveHome (key)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms isolate)
open BoxedMethod.MethodFlow (fire dispatches)
open BoxedBrand (Slots)
variable {h t : StringHome.World} {i j f : Nat} {r : Ref} {s : Text}

theorem combine_iff {op x out} :
    combine r op s x = some out ↔ Converted r op s x out := by
  refine ⟨converted,?_⟩
  rintro ⟨valid,_,reply,cast,done⟩
  rw [combine,valid,convert,Conversion.Exotic.run_iff.mpr cast]
  exact done

theorem executed_iff {x out} :
    Use.run r i x = some out ↔ Executes r x out := by
  refine ⟨executes,?_⟩
  intro hit
  cases hit with
  | @direct s boxed m valid read =>
    have seen := (data_read.mp (lookup_iff.mpr (read quiet))).1
    dsimp only [Use.run]
    rw [seen,valid]
    rfl
  | apply valid _ done => rw [Use.run,ite_eq_left valid,done]
  | op converted => exact combine_iff.mpr converted

theorem independent (r i j x) : Use.run r i x = Use.run r j x := by
  cases eq : Use.run r i x with
  | some out => exact (executed_iff.mpr (executed_iff.mp eq)).symm
  | none =>
    cases other : Use.run r j x with
    | none => rfl
    | some out =>
      rw [executed_iff.mpr (executed_iff.mp other)] at eq
      cases eq

end JsProof.Test262.StringMethod.HomeFlow
