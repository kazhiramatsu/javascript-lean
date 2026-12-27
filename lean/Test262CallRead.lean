import Test262CallSyntax

/-! Both comma-separated productions consume their closing delimiter.
Only a final comma may be followed by the delimiter. Elisions and
expressions with unmodeled side effects are not accepted. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.ArgumentCalls.Read
open Destructuring.Read (take items)
open JsProof.Test262.Runtime (Lexeme)
open Objects

def literal : Reader V
  | ⟨.number n,_⟩ :: rest => some (.primitive (.number (.ofNat n)),rest)
  | ⟨.str s,_⟩ :: rest => some (.primitive (.text s),rest)
  | ⟨.word "undefined",_⟩ :: rest => some (.undef,rest)
  | ⟨.word "null",_⟩ :: rest => some (.primitive .null,rest)
  | ⟨.word "false",_⟩ :: rest => some (.primitive (.flag false),rest)
  | ⟨.word "true",_⟩ :: rest => some (.primitive (.flag true),rest)
  | _ => none

def dense (ts : Tokens) : Option (List V × Tokens) := do
  let (xs,tail) ← items .rb none literal ts.length (← take [.lb] ts)
  guard (xs.length ≤ Arrays.maxLength)
  return (xs,tail)

def argument : Reader Actual
  | ⟨.word "...",_⟩ :: ⟨.word "arr",_⟩ :: rest => some (.binding,rest)
  | ⟨.word "...",_⟩ :: ts => do
    let (xs,rest) ← dense ts
    return (.spread xs,rest)
  | ts => do
    let (v,rest) ← literal ts
    return (.single v,rest)

def property : Reader Property
  | ⟨.dot,_⟩ :: ⟨.word "length",_⟩ :: rest => some (.length,rest)
  | ⟨.lb,_⟩ :: ⟨.number n,_⟩ :: ⟨.rb,_⟩ :: rest => do
    guard (n < Arrays.maxLength)
    return (.index n,rest)
  | _ => none

def assertion (ts : Tokens) : Option (Check × Tokens) := do
  let (k,ts) ← property (← AsyncDelegate.assertAt "arguments" ts)
  let (expected,ts) ← literal (← take [.comma] ts)
  return (⟨k,expected⟩,← AsyncDelegate.message ts)

def checks : Nat → Reader (List Check)
  | 0,_ => none
  | n+1,ts => do
    if let some tail := take [.word "callCount",.eq,.word "callCount",.plus,.number 1,.semi,.rc] ts then
      return ([],tail)
    let (test,rest) ← assertion ts
    let (more,tail) ← checks n rest
    return (test::more,tail)

def body (ts : Tokens) : Option (List Check × Tokens) := do
  let (tests,tail) ← checks ts.length (← take [.lp,.rp,.lc] ts)
  guard (!tests.isEmpty)
  return (tests,tail)

-- The async prefix and the following function keyword or star cannot
-- be separated by a line terminator.
def prefixAsync : Reader Bool
  | ⟨.word "async",_⟩ :: ⟨k,false⟩ :: rest => some (true,⟨k,false⟩::rest)
  | ⟨.word "async",_⟩ :: _ => none
  | ts => some (false,ts)

def kind (asyncFlag : Bool) (ts : Tokens) : Option (Kind × Tokens) := do
  if let some tail := take [.star] ts then
    return (if asyncFlag then .asyncGenerator else .generator,tail)
  guard (!asyncFlag)
  return (.function,ts)

def functionDef (ts : Tokens) : Option (Method × Tokens) := do
  let init := take [.word "var",.word "ref",.semi,.word "ref",.eq] ts
  let (asyncFlag,ts) ← prefixAsync (init.getD ts)
  let (mode,ts) ← kind asyncFlag (← take [.word "function"] ts)
  if init.isSome then
    let named := take [.word "g"] ts
    let (tests,rest) ← body (named.getD ts)
    return (⟨.expression named.isSome,mode,tests⟩,← take [.semi] rest)
  let (tests,rest) ← body (← take [.word "ref"] ts)
  return (⟨.declaration,mode,tests⟩,rest)

def methodDef (ts : Tokens) : Option ((Bool × Kind × List Check) × Tokens) := do
  let (asyncFlag,ts) ← prefixAsync ts
  let (mode,ts) ← kind asyncFlag ts
  let ⟨.word name,_⟩ :: rest := ts | none
  guard (name == "method" || name == "#method")
  let (tests,tail) ← body rest
  return ((name == "#method",mode,tests),tail)

def objectDef (ts : Tokens) : Option (Method × Tokens) := do
  let ts ← take [.word "var",.word "obj",.eq,.lc] ts
  let ((hidden,mode,tests),ts) ← methodDef ts
  guard (!hidden)
  return (⟨.object,mode,tests⟩,← take [.rc,.semi] ts)

def getter (isStatic : Bool) (ts : Tokens) : Option Tokens := do
  let ts ← if isStatic then take [.word "static"] ts else some ts
  let ts ← take [.word "get",.word "method",.lp,.rp,.lc] ts
  take [.word "this",.dot,.word "#method",.semi,.rc] (← AsyncDelegate.returning ts)

def classDef (ts : Tokens) : Option (Method × Tokens) := do
  let assign := take [.word "var",.word "C",.eq,.word "class",.lc] ts
  let ts ← assign <|> take [.word "class",.word "C",.lc] ts
  let stat := take [.word "static"] ts
  let ((hidden,mode,tests),ts) ← methodDef (stat.getD ts)
  let ts ← if hidden then getter stat.isSome ts else some ts
  let rest ← if assign.isSome then take [.rc,.semi] ts else take [.rc] ts
  return (⟨.classMethod assign.isSome stat.isSome hidden,mode,tests⟩,rest)

end JsProof.Test262.ArgumentCalls.Read
