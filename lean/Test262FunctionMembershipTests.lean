import Test262FunctionMembershipLoop

/-! Model independent visible sections. The reader enforces declaration order, distinct bindings and scope boundaries. Only the two traversals of the same array share a variable across assertion blocks. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionMembership
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight truth tag Picked ordinary hooks readAt)

inductive Test where
  | define (s : Site)
  | userHook (answer expected : Bool)
  | construct (operator direct : Bool)
  | primitives (limits : Limits)
  | directCall (p : Probe)
  | bindings (a b c : Bool)
  | configurable (expected : Bool)
  | invalidProxy (typeError : Bool)
  deriving Lean.ToExpr

abbrev Program := List Test

def Test.check : Test → Bool
  | .define s => s.valid
  | .userHook answer expected => decide (answer = expected)
  | .construct operator fn => checkNew operator fn
  | .primitives p => p.check
  | .directCall p => decide (direct p = some p.expected)
  | .bindings a b c => decide ((a,b,c) = (true,true,true))
  | .configurable expected => decide (expected = false)
  | .invalidProxy typeError => typeError

def Test.Valid : Test → Prop
  | .define s => Effects s
  | .userHook answer expected =>
    (custom answer).Applied user (.object empty) (.object 15) (.normal expected,user)
  | .construct operator fn => CheckedNew operator fn
  | .primitives p => Checks p
  | .directCall p => Direct p
  | .bindings a b c => Calls a b c
  | .configurable expected => Picked initial fnCtor (key "prototype") 1 ∧
    fp.own tag = some (.data (.object method) false false expected)
  | .invalidProxy typeError => typeError = true ∧ Handler.Rejected

end JsProof.Test262.FunctionMembership
