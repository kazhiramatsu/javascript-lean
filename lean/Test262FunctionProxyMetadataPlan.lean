import Test262FunctionProxyMetadataTrap

/-! Keep the original assertions separate from the reported target descriptor, the trap results and the computed fields on the wrapper. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionProxyMetadata
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.BoundMetadata (Slot)
open BoundProperties (lengthKey nameKey)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)

structure Header where
  traps : Traps
  name : Datum
  length : Datum
  deriving Lean.ToExpr

def inspect {S} (call : Calls S) (h : Heap S) (i : ObjectId) (k : Key) (expected : Datum) :
    Option (Heap S) := do
  let (.normal v,t) ← Objects.get call h i k (.object i) 4 | none
  guard (Test262.Properties.same v (.primitive expected))
  return t

theorem inspected {S} {call : Calls S} {h t : Heap S} {i k v}
    (ok : inspect call h i k v = some t) :
    Get call h i k (.object i) 4 (.normal (.primitive v),t) := by
  obtain ⟨⟨tag,u⟩,read,next⟩ := Assign.bind_some_iff.mp ok
  cases tag with
  | normal x =>
    obtain ⟨yes,eq⟩ := DescriptorScripts.guard_then.mp next
    cases eq
    have same : x = .primitive v := (Test262.Properties.same_iff _ _).mp yes
    subst x
    exact get_iff.mpr read
  | _ => cases next

def order := [Event.proto,.describe,.readLength,.readName]

def exercise (p : Header) : Option History := do
  let (.normal i,t) ← BoundTransport.bind (operations p.traps) 10 0 world | none
  guard (decide (t.extra = order))
  let u ← inspect noCall t i nameKey p.name
  inspect noCall u i lengthKey p.length

end JsProof.Test262.FunctionProxyMetadata
