import Test262MethodMetadata
import Test262MethodExtensions

/-! ECMAScript 2027 draft, Atomics.pause. No shared-memory effects are executed. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AtomicsMetadata
open Properties

def table := MethodExtensions.pause

abbrev Tokens := MethodMetadata.Tokens
abbrev Program := MethodMetadata.Program
abbrev lexAll := MethodMetadata.lexAll
abbrev parse := MethodMetadata.parse

def check := MethodMetadata.check table
def Pass := MethodMetadata.Pass table

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  MethodMetadata.pass bind comment tokens parsed ok strict

end JsProof.Test262.AtomicsMetadata
