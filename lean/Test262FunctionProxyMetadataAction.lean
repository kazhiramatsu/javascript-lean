import Test262FunctionProxyMetadataEdit

/-! Every accepted edit carries the descriptor relation. Every successful assertion entails an actual read of the selected operand. -/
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

theorem stepped {f a t} (ok : step f a = some t) : Step f a t := by
  cases a with
  | edit field v =>
    obtain ⟨g,changed,eq⟩ := Assign.bind_some_iff.mp ok
    cases eq
    exact .edit (FunctionSurface.defined changed)
  | renew => cases ok; exact .renew
  | rebind => exact .rebind (rebound ok)
  | assertion b field v =>
    obtain ⟨i,id,next⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨h,read,eq⟩ := Assign.bind_some_iff.mp next
    cases eq
    exact .assertion id (inspected read)

def run : List Action → Frame → Option Frame
  | [],f => some f
  | a::as,f => do run as (← step f a)

inductive Steps : List Action → Frame → Frame → Prop where
  | done : Steps [] f f
  | more : Step f a t → Steps as t u → Steps (a::as) f u

theorem executed {as f t} (ok : run as f = some t) : Steps as f t := by
  induction as generalizing f with
  | nil => cases ok; exact .done
  | cons x xs ih =>
    obtain ⟨g,first,tail⟩ := Assign.bind_some_iff.mp ok
    exact .more (stepped first) (ih tail)

end JsProof.Test262.FunctionProxyMetadata
