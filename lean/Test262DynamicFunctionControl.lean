import Test262DynamicFunctionTerms

/-! Successful scripts either call the generated function, inspect it
or check a conversion error. Fallback error constructors inside try
and catch are accepted only on paths where they are never reached. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DynamicFunction
open BoundInvocation (Input Reader)
open FunctionGate (finalCall)

def diagnostic : Input → Option Input
  | .word "throw" :: .word "new" :: .word "Test262Error" :: .lp :: .str _ :: ts =>
    match ts with
    | .rp :: .semi :: .rc :: tail => some tail
    | .plus :: .word e :: .rp :: .semi :: .rc :: tail => do
      guard (BoundInvocation.identifier e)
      return tail
    | _ => none
  | _ => none

def handler : Reader String
  | .word "catch" :: .lp :: .word e :: .rp :: .lc :: rest => do
    guard (BoundInvocation.identifier e)
    return (e,rest)
  | _ => none

def caught (name : String) : Reader Guarded
  | .word "assert" :: .lp :: .word e :: .word "instanceof" :: .word "SyntaxError" :: ts => do
    guard (name == e)
    let .rc :: rest ← finalCall ts | none
    return (.syntaxError,rest)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word e :: .comma :: ts => do
    guard (name == e)
    let (v,tail) ← scalar ts
    let .rc :: rest ← finalCall tail | none
    return (.thrown v,rest)
  | _ => none

def guarded : Reader Guarded
  | .rc :: ts => do
    let (_,more) ← handler ts
    return (.normal,← diagnostic more)
  | ts => do
    let (name,more) ← handler (← diagnostic ts)
    caught name more

def creation : Reader (String × Builder × Guarded)
  | .word "try" :: .lc :: ts => do
    let ((fn,b),more) ← build ts
    let (expected,rest) ← guarded more
    return ((fn,b,expected),rest)
  | ts => do
    let ((fn,b),rest) ← build ts
    return ((fn,b,.normal),rest)

def expected : Reader Expect
  | .word "this" :: ts => some (.current,ts)
  | ts => do
    let (v,rest) ← scalar ts
    return (.scalar v,rest)

def assertion (fn : String) : Reader Query
  | .word "assert" :: .lp :: .word x :: .word "instanceof" :: .word "Function" :: ts => do
    guard (x == fn)
    return (.member,← finalCall ts)
  | .word "assert" :: .lp :: .word x :: .lp :: ts => do
    guard (x == fn)
    let (args,rest) ← arguments 32 ts
    return (.result args .truth,← finalCall rest)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word x ::
    .dot :: .word "constructor" :: .comma :: .word "Function" :: ts => do
    guard (x == fn)
    return (.constructor,← finalCall ts)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word x :: .lp :: ts => do
    guard (x == fn)
    let (args,.comma :: more) ← arguments 32 ts | none
    let (v,rest) ← expected more
    return (.result args v,← finalCall rest)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word x :: .comma :: ts => do
    guard (BoundInvocation.identifier x && x != fn)
    let (v,rest) ← scalar ts
    return (.assigned x v,← finalCall rest)
  | _ => none

def hoisted : Input → Option (List String)
  | [] => some []
  | .word "var" :: .word x :: .semi :: ts => do
    return x::(← hoisted ts)
  | _ => none

def assertions (fn : String) : Nat → Input → Option (List Query × List String)
  | 0,_ => none
  | n+1,ts => do
    if let some (q,more) := assertion fn ts then
      let (qs,names) ← assertions fn n more
      return (q::qs,names)
    return ([],← hoisted ts)

end JsProof.Test262.DynamicFunction
