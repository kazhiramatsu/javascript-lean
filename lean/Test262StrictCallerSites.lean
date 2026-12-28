import Test262StrictCallerNames

/-! Both literal and ordinary DefineProperty accessors select the same
kind of call. The parser checks the actual receiver and key against the
allocation and keeps the setter's real argument. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.StrictCaller
open BoundInvocation (Input Reader)
open Values (Text)

def signature (kind : String) : Reader (Option String)
  | .lp :: .rp :: .lc :: ts => do
    guard (kind == "get")
    return (none,ts)
  | .lp :: .word x :: .rp :: .lc :: ts => do
    guard (kind == "set")
    return (some x,ts)
  | _ => none

def useObject (name : String) (key : Text) (literal : Bool)
    (param : Option String) (inner : Chain) (ts : Input) : Option (Chain × Input) := do
  let .word x :: .dot :: .word prop :: more ← assertion ts | none
  guard (decide (name = x) && decide (key = Assignments.ascii prop))
  match more with
  | .semi :: rest =>
    return (Chain.cons (.accessor name key literal param .read) inner,rest)
  | .eq :: .number n :: .semi :: rest =>
    return (Chain.cons (.accessor name key literal param (.write n)) inner,rest)
  | _ => none

def objectLiteral (name : String) : Reader Chain
  | .word flavor :: .word prop :: ts => do
    let (arg,body) ← signature flavor ts
    let (inner,.rc :: .rc :: more) ← nested 8 body | none
    useObject name (Assignments.ascii prop) true arg inner (optionalSemi more)
  | .rc :: .semi :: .word "Object" :: .dot :: .word "defineProperty" :: .lp ::
    .word x :: .comma :: .str key :: .comma :: .lc :: .word flavor :: .colon ::
    .word "function" :: ts => do
    guard (decide (x = name))
    let (arg,body) ← signature flavor ts
    let (inner,.rc :: .rc :: .rp :: .semi :: more) ← nested 8 body | none
    useObject name key false arg inner more
  | _ => none

def generatedBinding (x : String) (useNew : Bool) : Reader Chain
  | .lp :: .str code :: .rp :: .semi :: ts => do
    let (actual,rest) ← direct (← assertion ts)
    guard (decide (x = actual))
    return (← generated (.built x useNew) code,rest)
  | _ => none

def root : Reader Chain
  | .word "var" :: .word x :: .eq :: .lc :: ts => objectLiteral x ts
  | .word "var" :: .word x :: .eq :: .word "Function" :: ts =>
    generatedBinding x false ts
  | .word "var" :: .word x :: .eq :: .word "new" :: .word "Function" :: ts =>
    generatedBinding x true ts
  | .word "var" :: .word x :: .eq :: .word "eval" :: .semi :: ts => do
    let .word actual :: .lp :: .str code :: .rp :: .semi :: tail ← assertion ts | none
    guard (decide (x = actual))
    return (← generated (.indirect x) code,tail)
  | ts => do
    if let some ((name,declared),body) := named ts then
      let (inner,.rc :: more) ← nested 8 body | none
      let (method,rest) ← invoke name (← assertion (optionalSemi more))
      return (Chain.cons (.named name declared method) inner,rest)
    callback (← assertion ts)

end JsProof.Test262.StrictCaller
