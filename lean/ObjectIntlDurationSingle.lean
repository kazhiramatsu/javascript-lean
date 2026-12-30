import ObjectIntlDurationWalk

/-!
A single numeric duration property is set once. Every other key is skipped as undefined, including keys earlier in the specification's Get order. The resulting verdict is determined by the mathematical integer of the actual binary64 value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Duration
open Values (Number)
open JsProof.Test262.NumberOps (Exact)
open Digits.Access (literal)
def single (k : Axis) (x : Number) : Digits.Access.Entries := [(k.name,.primitive (.number x))]

def outcome (k : Axis) (z : Int) : Report := ⟨order,finish (k.put {} z) true⟩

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

theorem onlyOne (k : Axis) {x : Number} {z : Int} (units : Exact (.number x) z) :
    evaluate (single k x) = some (outcome k z) := by
  apply Converted.run
  change Full (literal (single k x)) order {} false (finish (k.put {} z) true)
  unfold order
  cases k <;>
    repeat' first
    | refine step rfl ?_
    | refine fill rfl units ?_
    | exact endOf

end JsProof.Objects.Intl.Duration
