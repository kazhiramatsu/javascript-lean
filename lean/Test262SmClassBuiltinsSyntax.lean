import ObjectTypedArray

/-!
Type constructor requests by admissible input form. Unsupported numeric arity combinations and absent executors have no representation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassBuiltins
open Objects
open TypedArrays (Element)

inductive Native where
  | evalError | rangeError | reference | syntaxError | typeError | uri
  deriving Lean.ToExpr
inductive Collection where
  | map | set | weakMap | weakSet
  deriving Lean.ToExpr
inductive Clock where
  | current | instant | components
  deriving Lean.ToExpr
inductive Pattern where
  | empty | literal | string
  deriving Lean.ToExpr
inductive Items where
  | empty | count | whole | singleton | mixed
  deriving Lean.ToExpr
inductive View where
  | empty | count | clone | buffer
  deriving Lean.ToExpr

-- The type excludes illegal combinations such as new DataView()
-- with the buffer missing or new Promise() with no executor.
inductive Job where
  | function | object | boolean | error | native (kind : Native)
  | number | date (mode : Clock) | regexp (mode : Pattern)
  | collection (kind : Collection) | buffer | shared
  | data (foreign : Bool) | string | array (mode : Items)
  | typed (element : Element) (mode : View) | promise
  deriving Lean.ToExpr

structure Expectations where
  subclass : Bool
  parent : Bool
  array : Bool
  called : Bool
  deriving Lean.ToExpr

structure Pair where
  repeats : Nat
  left : Bool
  right : Bool
  deriving Lean.ToExpr

structure Program where
  assertions : Expectations
  properties : Pair
  before : List Job
  after : List Job
  deriving Lean.ToExpr

def Columns : List Element :=
  [.int8,.uint8,.clamped,.int16,.uint16,.int32,.uint32,.float32,.float64]

def column (e : Element) : List Job :=
  [.typed e .empty,.typed e .count,.typed e .clone,.typed e .buffer]

def allJobs (p : Program) (shared : Bool) :=
  p.before ++ Columns.flatMap column ++ p.after ++ if shared then [.shared] else []

def Job.isArray : Job → Bool | .array .. => true | _ => false

def Job.checks (repeats : Nat) (j : Job) :=
  1 + (if j.isArray then 3 else 2) + (if j.isArray then 3 else 2) + 2*repeats

def checks (p : Program) (shared : Bool) :=
  ((allJobs p shared).map (Job.checks p.properties.repeats)).sum

end JsProof.Test262.SmClassBuiltins
