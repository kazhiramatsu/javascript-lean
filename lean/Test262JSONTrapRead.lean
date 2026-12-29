import Test262JSONTrapRun

/-! Read the object and array targets, the handler's trap, the
injection callback and both assertions independently. Only literal
keys and values and fresh non-shadowing bindings are admitted. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.JSONTrap
open Objects
open BoundInvocation (Input Reader)
open PrototypeGuards (consume)
open PrototypeGlobals (finish)
open JSONGetter (raiseBody)

abbrev lexAll := JSONReviver.lexAll

def ownField : Reader Key
  | .word name :: .colon :: ts => do
    guard (JSONMember.propertyName name)
    guard (name ≠ "__proto__")
    return (GeneratorMeta.key name,ts)
  | .number n :: .colon :: ts => do
    guard (n < 4096)
    return (Assign.indexKey n,ts)
  | _ => none

def target : Reader Target
  | .lb :: .rb :: ts => some (.empty true,ts)
  | .lc :: .rc :: ts => some (.empty false,ts)
  | .lb :: ts => do
    let (lit,.rb :: ts) ← JSONDirect.literal ts | none
    return (.element lit,ts)
  | .lc :: ts => do
    let (k,ts) ← ownField ts
    let (lit,.rc :: ts) ← JSONDirect.literal ts | none
    return (.field k lit,ts)
  | _ => none

def setup (ts : Input) : Option (Option String × Input) := do
  if let .word "var" :: .word name :: .eq :: .lc :: .word "valueOf" :: ts := ts then
    guard (BoundInvocation.identifier name)
    let ts ← raiseBody (← consume [.colon,.word "function",.lp,.rp] ts)
    return (some name,← consume [.rc,.semi] ts)
  return (none,ts)

def getBody (captured : Option String) : Reader Trap
  | .word a :: .comma :: .word b :: .rp :: .lc :: ts => do
    guard (BoundInvocation.distinct (a::b::captured.toList))
    let (name,ts) ← JSONInspection.condition b ts
    guard (Key.string name = Assign.lengthKey)
    match captured with
    | none =>
      return (.length,← consume [.rc] (← raiseBody ts))
    | some variableName =>
      return (.valueOf,← consume [.lc,.word "return",.word variableName,.semi,.rc,.rc] ts)
  | _ => none

def throwing : Reader Trap
  | .word "deleteProperty" :: ts => some (.remove,ts)
  | .word "defineProperty" :: ts => some (.define,ts)
  | .word "ownKeys" :: ts => some (.keys,ts)
  | _ => none

def parameters : Input → Option Input
  | .rp :: ts => some ts
  | .word a :: .comma :: .word b :: .rp :: ts => do
    guard (BoundInvocation.distinct [a,b])
    return ts
  | _ => none

def handlerBody (captured : Option String) : Reader Trap
  | .word "get" :: .colon :: .word "function" :: .lp :: ts => getBody captured ts
  | ts => do
    guard captured.isNone
    let (kind,ts) ← throwing ts
    let ts ← parameters (← consume [.colon,.word "function",.lp] ts)
    return (kind,← raiseBody ts)

def assertion : Reader Expected
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word name :: ts => do
    let error ← match name with
      | "Test262Error" => some Expected.user
      | "TypeError" => some Expected.typeError
      | _ => none
    let ts ← consume [.comma,.word "function",.lp,.rp,.lc,.word "JSON",.dot,.word "parse",.lp] ts
    return (error,ts)
  | _ => none

def assignment (binding : String) : Reader Nat
  | .word "this" :: .lb :: .number index :: .rb :: .eq :: .word name :: ts => do
    guard (binding = name)
    guard (index < 4096)
    return (index,ts)
  | _ => none

def callbackBody (binding : String) : Reader (Nat × Option Values.Text)
  | .rp :: .lc :: ts => do
    let (i,.semi :: .rc :: ts) ← assignment binding ts | none
    return ((i,none),ts)
  | .word a :: .comma :: .word value :: .rp :: .lc :: ts => do
    guard (BoundInvocation.distinct [binding,a,value])
    let (trigger,.lc :: ts) ← JSONInspection.condition value ts | none
    let (i,ts) ← assignment binding ts
    let ts ← consume [.semi,.rc,.word "return",.word value,.semi,.rc] ts
    return ((i,some trigger),ts)
  | _ => none

def active (tokens : Input) : Option Program := do
  let (captured,.word "var" :: .word binding :: .eq :: ts) ← setup tokens | none
  guard (BoundInvocation.distinct (binding::captured.toList))
  let (input,.comma :: .lc :: ts) ← target (← consume [.word "new",.word "Proxy",.lp] ts)
    | none
  let (trap,ts) ← handlerBody captured ts
  let (expected,.str body :: ts) ← assertion (← consume [.rc,.rp,.semi] ts) | none
  let ts ← consume [.comma,.word "function",.lp] ts
  let ((slot,whenText),ts) ← callbackBody binding ts
  let [] ← finish (← consume [.rp,.semi,.rc] ts) | none
  return ⟨input,trap,body,slot,whenText,expected,none⟩

def dead : Input → Option Program
  | .word "var" :: .word handle :: .eq :: ts => do
    let (input,ts) ← target (← consume [.word "Proxy",.dot,.word "revocable",.lp] ts)
    let .word counter :: ts ← consume [.comma,.lc,.rc,.rp,.semi,.word "var"] ts | none
    guard (BoundInvocation.distinct [handle,counter])
    let ts ← consume [.eq,.number 0,.semi,.word handle,.dot,.word "revoke",.lp,.rp,.semi] ts
    let (expected,.str body :: ts) ← assertion ts | none
    let ts ← consume [.comma,.word "function",.lp,.rp,.lc] ts
    let (slot,ts) ← assignment handle ts
    let ts ← consume [.dot,.word "proxy",.semi,.word counter,.addEq,.number 1,
      .semi,.rc,.rp,.semi,.rc] ts
    let .number expectedCount :: ts ← consume [.word "assert",.dot,.word "sameValue",.lp,
      .word counter,.comma] (← finish ts) | none
    let [] ← finish ts | none
    return ⟨input,.revoked,body,slot,none,expected,some expectedCount⟩
  | _ => none

def parse (tokens : Runtime.Tokens) : Option Program := do
  let ts ← JSONReviver.separated tokens
  active ts <|> dead ts

end JsProof.Test262.JSONTrap
