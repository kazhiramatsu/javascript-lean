import FlowTypedArrayInheritanceLookup

/-!
A preceding alias comparison is allowed only for a data method.
Look up the right-hand method on the shared object for its own
side and key. The successful case validates a Get of the left side
for an arbitrary call implementation with the concrete receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedArrayInheritanceComposition
open Objects TypedArrays TypedArrayFamily TypedArrayInheritance Flow.Linear
open TypedArrayProperties (propertyKey)
open DataViewFlow (Trace)
variable {kind : Element} {s r : Side} {key : TypedArrayBrands.Member} {cb : Callback}
  {d : Descriptor} {alias : Option Subject} {f : Features} {enabled : Bool} {family : Family}
  {pr : TypedArrayInheritance.Program} {strict : Bool}


def method (kind : Element) (rhs : Subject) (id : ObjectId) : Code Unit Unit :=
  fetch ((projection kind rhs.side rhs.key).node rhs.side.parent) fun target =>
    Flow.Linear.require
      (target.own (propertyKey rhs.key) = some (.data (.object id) true false true))
      (.done ())

theorem method_iff {rhs : Subject} {id : ObjectId} :
    Trace (method kind rhs id) () () () ↔
      shared rhs.side rhs.key = some (.data (.object id) true false true) := by
  rw [Trace,Flow.VM.execution_iff,method,parent_node,fetch,require_iff,shared_key]
  exact and_iff_left .done

def compare (kind : Element) (d : Descriptor) : Option Subject → Code Unit Unit
  | none => .done ()
  | some rhs => match d with
    | .data (.object id) true false true => method kind rhs id
    | _ => .blocked "method identity needs an inherited data property"

theorem compare_iff :
    Trace (compare kind d alias) () () () ↔ Identity d alias := by
  constructor
  · intro ran
    cases alias with
    | none => exact .skip
    | some rhs =>
      cases d with
      | accessor => cases Flow.VM.execution_iff.mp ran
      | data v w e c =>
        cases v with
        | primitive => cases Flow.VM.execution_iff.mp ran
        | symbol => cases Flow.VM.execution_iff.mp ran
        | object mid =>
          cases w <;> cases e <;> cases c <;>
            first | exact .same (method_iff.mp ran) | cases Flow.VM.execution_iff.mp ran
  · intro good
    cases good with
    | skip => exact Flow.VM.execution_iff.mpr .done
    | same found => exact method_iff.mpr found

theorem compare_reads {rhs : Subject} (miss : field s key = none) (found : shared s key = some d)
    (ran : Trace (compare kind d (some rhs)) () () ()) :
    ∃ mid, (parentNode rhs.side rhs.key).own (propertyKey rhs.key) =
        some (.data (.object mid) true false true) ∧
      ∀ call : Calls Unit, Get call (projection kind s key) (address s kind)
        (propertyKey key) (.object (address s kind)) 2
        (.normal (.object mid),projection kind s key) := by
  cases compare_iff.mp ran with
  | same eq => exact ⟨_,(shared_key _ _).trans eq,method_read miss found kind⟩

end JsProof.Test262.TypedArrayInheritanceComposition
