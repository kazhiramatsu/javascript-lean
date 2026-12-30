import ObjectIntlDurationParts

/-!
Convert all seven-present time fields and the three absent calendar
fields. Reads in the record are ordered by property name, while a
separate Object.keys enumeration uses declaration order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Duration
open Values (Number)
open JsProof.Test262.NumberOps (Exact)
open Digits.Access (literal)

private def Full (o : Object) (axes : List Axis) (d : Record) (seen : Bool) (result : Verdict) :=
  Converted o axes d seen ⟨axes,result⟩

private theorem step {o : Object} {k : Axis} {ks d seen verdict} (absent : Digits.Access.peek o k.name = .undef)
    (rest : Full o ks d seen verdict) : Full o (k::ks) d seen verdict :=
  Converted.skip (rest:=⟨ks,verdict⟩) absent rest

private theorem fill {o : Object} {k : Axis} {ks d seen verdict x z}
    (present : Digits.Access.peek o k.name = .primitive (.number x))
    (exactValue : Exact (.number x) z) (rest : Full o ks (k.put d z) true verdict) :
    Full o (k::ks) d seen verdict :=
  Converted.set (rest:=⟨ks,verdict⟩) present exactValue rest

private theorem endOf {o d seen} : Full o [] d seen (finish d seen) :=
  Converted.exhausted (completed _ _)


theorem Precise.evaluated {p : Parts} (ok : Precise p) (neg : Bool) :
    evaluate (p.bag neg) = some ⟨order,finish (p.record neg) true⟩ := by
  apply Converted.run
  change Full (literal (p.bag neg)) order {} false (finish (p.record neg) true)
  unfold order
  refine fill rfl ((ok .days).signed neg) ?_
  refine fill rfl ((ok .hours).signed neg) ?_
  refine fill rfl ((ok .microseconds).signed neg) ?_
  refine fill rfl ((ok .milliseconds).signed neg) ?_
  refine fill rfl ((ok .minutes).signed neg) ?_
  refine step rfl ?_
  refine fill rfl ((ok .nanoseconds).signed neg) ?_
  refine fill rfl ((ok .seconds).signed neg) ?_
  exact step rfl (step rfl endOf)

end JsProof.Objects.Intl.Duration
