import ObjectBufferReplay
import Test262DataViewNumericScan

/-! Finite Scripts that allocate, update and inspect ordinary unshared
buffers. Reuse fixed allocations and the conversion boundary of the
range reader. Temporary objects occur only in coercion positions. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.DataViewBytes
open Objects DataViews DataViewRange

abbrev lexAll := DataViewNumericScan.lexAll

inductive Atom where
  | arg (value : Arg)
  | symbol
  deriving Repr, Lean.ToExpr

inductive HookName where
  | valueOf | toString | toPrimitive
  deriving Repr, Lean.ToExpr

inductive Index where
  | atom (a : Atom)
  | box (a : Atom)
  | returning (key : HookName) (body : Atom)
  | plain
  | array (joined : Values.Text)
  deriving Repr, Lean.ToExpr

inductive Order where
  | atom (a : Atom)
  | box (a : Atom)
  | object
  deriving Repr, Lean.ToExpr

structure Call where
  receiver : String
  op : Operation
  index : Index
  payload : Option Arg
  little : Order
  deriving Repr, Lean.ToExpr

inductive Source where
  | apply (call : Call)
  | metadata (name : String) (key : DataViews.Getter)
  | byte (name : String) (index : Nat)
  | name (localId : String)
  deriving Repr, Lean.ToExpr

inductive Action where
  | bind (name : String) (init : Init) (fresh : Bool)
  | factory (name : String) (key : Hook) (ret : SearchScripts.Scalar)
  | invoke (call : Call) (sink : Option (String × Bool))
  | test (source : Source) (expected : Expect)
  deriving Repr, Lean.ToExpr

abbrev Program := List Action

def assertion : Action → Bool
  | .test .. => true
  | _ => false

end JsProof.Test262.DataViewBytes
