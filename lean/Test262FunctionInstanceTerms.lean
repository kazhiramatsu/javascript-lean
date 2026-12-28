import Test262FunctionInstanceRun

/-! One symbol key, two call forms and closed setup operations.
Every function body admitted as a trap must throw a fresh harness
error. Names and literal keys are resolved before execution. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.FunctionInstance
open BoundInvocation (Input Reader)

def exceptionBody : Input → Option Input
  | .word "function" :: .lp :: .rp :: .lc :: .word "throw" :: .word "new" ::
    .word "Test262Error" :: .lp :: .rp :: .semi :: .rc :: ts => some ts
  | _ => none

def seed : Reader Seed
  | .word "function" :: .lp :: .rp :: .lc :: .rc :: .semi :: ts => some (.factory,ts)
  | .word "new" :: .word "Proxy" :: .lp :: .lc :: .rc :: .comma :: .lc ::
    .word "getPrototypeOf" :: .colon :: ts => do
    let .rc :: .rp :: .semi :: rest ← exceptionBody ts | none
    return (.proxy,rest)
  | .word "new" :: .word x :: .lp :: .rp :: .semi :: ts => do
    guard (BoundInvocation.identifier x)
    return (.create x,ts)
  | .word "Object" :: .dot :: .word "create" :: .lp :: .word x :: .rp :: .semi :: ts => do
    if x == "null" then return (.child none,ts)
    guard (BoundInvocation.identifier x)
    return (.child (some x),ts)
  | .word "Object" :: .dot :: .word "getOwnPropertyDescriptor" :: .lp :: .lc ::
    .word "get" :: .word name :: .lp :: .rp :: .lc :: .rc :: .rc ::
    .comma :: .str k :: .rp :: .dot :: .word "get" :: .semi :: ts => do
    guard (k == Assignments.ascii name)
    return (.accessor k,ts)
  | .word x :: .dot :: .word "bind" :: .lp :: .rp :: .semi :: ts => do
    guard (BoundInvocation.identifier x)
    return (.bind x,ts)
  | _ => none

def instruction : Reader Instruction
  | .word "var" :: .word name :: .eq :: ts => do
    let (value,rest) ← seed ts
    return (.declare name value,rest)
  | .word x :: .dot :: .word "prototype" :: .eq :: ts => do
    guard (BoundInvocation.identifier x)
    let (v,.semi :: rest) ← FunctionGate.literal ts | none
    return (.update x v,rest)
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word x ::
      .comma :: .str k :: .comma :: .lc :: .word "get" :: .colon :: ts => do
    guard (k == Assignments.ascii "prototype" && BoundInvocation.identifier x)
    let .rc :: .rp :: .semi :: rest ← exceptionBody ts | none
    return (.poison x,rest)
  | _ => none

def hookSyntax : Input → Option Input
  | .lb :: .word "Symbol" :: .dot :: .word "hasInstance" :: .rb :: ts => some ts
  | _ => none

def operand (ts : Input) : Option (InputValue × Input) := do
  if let some (v,more) := FunctionGate.literal ts then return (.constant v,more)
  let .word x :: rest := ts | none
  guard (BoundInvocation.identifier x)
  return (.name x,rest)

def absent : InputValue := .constant (.scalar .undef)

def single : Reader InputValue
  | .rp :: ts => some (absent,ts)
  | ts => do
    let (v,.rp :: rest) ← operand ts | none
    return (v,rest)

def direct (name : Option String) (ts : Input) : Option (Expression × Input) := do
  let .lp :: rest ← hookSyntax ts | none
  let (v,tail) ← single rest
  return (.direct name v,tail)

def expression : Reader Expression
  | .word "function" :: .lp :: .rp :: .lc :: .rc :: ts => direct none ts
  | .word "Function" :: .dot :: .word "prototype" :: ts => do
    let .dot :: .word "call" :: .lp :: args ← hookSyntax ts | none
    if let .rp :: rest := args then return (.borrowed absent absent,rest)
    let (self,tail) ← operand args
    if let .rp :: rest := tail then return (.borrowed self absent,rest)
    let .comma :: more := tail | none
    let (arg,.rp :: rest) ← operand more | none
    return (.borrowed self arg,rest)
  | .word x :: ts => do
    guard (BoundInvocation.identifier x)
    direct (some x) ts
  | _ => none

end JsProof.Test262.FunctionInstance
