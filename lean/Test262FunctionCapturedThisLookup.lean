import Test262FunctionCapturedThisHeap

/-! The closure's local record is followed by the saved lexical chain. Resolution stops before consulting any outer bindings. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionCapturedThis
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open Objects.Compound.Env (Record Context Resolves resolve read)
open AsyncActivation (Receiver bindThis)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)
open FunctionEvalWithParam (base globalId entry literal receiver)

theorem located (s : Site) (outside : List Record) :
    resolve (ctx s) (mem s) (start s outside) =
    some (.normal (some (owner s)),mem s) := by
  cases s <;> rfl

theorem fetched (s : Site) :
    read (ctx s) (mem s) (some (owner s)) =
    some (.normal (owner s,.object target.1),mem s) := by
  cases s <;> rfl

def result (strict : Bool) (s : Site) :=
  bindThis globalId strict (receiver (owner s))

def invoke (strict : Bool) (s : Site) (outside : List Record) : Option V := do
  let (.normal (some r),h) ← resolve (ctx s) (mem s) (start s outside) | none
  let (.normal (r,.object id),_) ← read (ctx s) h (some r) | none
  guard (id = target.1)
  return bindThis globalId strict (receiver r)

theorem invoked (strict s outside) : invoke strict s outside = some (result strict s) := by
  cases s <;> rfl

theorem declarative (x) : result true (.parameter x) = .undef ∧
    result false (.parameter x) = .object globalId := ⟨rfl,rfl⟩

theorem object (strict) : result strict .property = .object objId := rfl

end JsProof.Test262.FunctionCapturedThis
