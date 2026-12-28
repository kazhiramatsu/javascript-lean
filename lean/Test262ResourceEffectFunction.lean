import Test262ResourceEffectSyntax

/-! Disposal methods, getters and callback bodies. Receiver-sensitive statements require a normal function or method. A formal parameter is resolved in the callback's scope before the captured variables. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ResourceEffect
open Objects
open GeneratorMeta (V key ascii num flag str)
open ResourceStack (Family load Reads load_iff plain native fixed makeFunction callable marker gate)
open ResourcePromise (World)

namespace Parse
open ProtoRealm.Read (take word)
open JsProof.Test262.Runtime (Lexeme)
open ProxyOrigin.Read (sameLine)
open ProxyCall.Read (assertionEnd)

def atom (allowThis : Bool) (param : Option String) (ts : Tokens) : Option (Atom × Tokens) := do
  if let some (v,t) := constant ts then return (.literal v,t)
  let (x,t) ← word ts
  if allowThis && x = "this" then return (.self,t)
  if param == some x then return (.parameter,t)
  guard (names.contains x)
  return (.variableRef x,t)

def push (allow : Bool) (param : Option String) (ts : Tokens) : Option (Body × Tokens) := do
  let t ← take [.word "disposed",.dot,.word "push",.lp] ts
  let pair := take [.lb] t
  let (a,t) ← atom allow param (pair.getD t)
  let (b,t) ← if pair.isSome then do
    let (x,t) ← name (← take [.comma] t)
    pure (some x,← take [.rb] t)
    else pure (none,t)
  return (.push a b,← finish (← take [.rp] t))

def block (allow : Bool) (param : Option String) (ts : Tokens) : Option (Body × Tokens) := do
  let t ← take [.lc] ts
  if let some t := take [.rc] t then return (.result .undef,t)
  if let some t := take [.word "throw"] t then
    sameLine t
    if let some t := take [.word "new",.word "MyError",.lp,.rp] t then
      return (.fail none,← finish t)
    let (x,t) ← name t
    return (.fail (some x),← finish t)
  if let some result := push allow param t then return result
  if let some t := take [.word "disposed",.eq,.word "true"] t then
    return (.mark none,← finish t)
  if let some (x,t') := name t then
    if let some tail := take [.increment] t' then
      sameLine t'
      guard (["useCount","adoptCount","deferCount"].contains x)
      return (.increment x,← finish tail)
  let (base,t) ← atom allow param t
  match base with
  | .self | .parameter =>
    return (.mark (some base),← finish (← take [.dot,.word "disposed",.eq,.word "true"] t))
  | _ => none

def parameters (ts : Tokens) : Option (Option String × Tokens) := do
  if let some t := take [.lp,.rp] ts then return (none,t)
  let (x,t) ← word (← take [.lp] ts)
  guard (["r","res","_"].contains x)
  return (some x,← take [.rp] t)

def expression (ts : Tokens) (method := false) : Option (Code × Tokens) := do
  let (a,t) ← asyncPrefix ts
  if let some t := take [.word "function"] t then
    let (param,t) ← parameters t
    let (b,t) ← block method param t
    return (⟨a,b⟩,t)
  let (param,t) ← parameters t <|> (do
    let (x,t) ← word t
    guard (["r","res","_"].contains x)
    return (some x,t))
  sameLine t
  let t ← take [.arrow] t
  if let some (v,t) := constant t then return (⟨a,.result v⟩,t)
  let (b,t) ← block false param t
  return (⟨a,b⟩,t)

def symbol (ts : Tokens) : Option (Family × Tokens) := do
  let (s,t) ← word (← take [.lb,.word "Symbol",.dot] ts)
  let k ← if s = "dispose" then some Resources.Kind.sync
    else if s = "asyncDispose" then some .async else none
  return (k,← take [.rb,.lp,.rp] t)

def touch (ts : Tokens) : Option (Access × Tokens) := do
  if let some t := take [.word "this",.dot,.word "disposeReadCount"] ts then
    sameLine t
    return (.count,← take [.increment,.semi] t)
  if let some t := take [.word "order",.dot,.word "push",.lp] ts then
    let ⟨.str label,_⟩ :: t := t | none
    return (.log label,← take [.rp,.semi] t)
  return (.none,ts)

def hook (ts : Tokens) : Option (Hook × Tokens) := do
  if let some t := take [.word "get"] ts then
    let (k,t) ← symbol t
    let (a,t) ← touch (← take [.lc] t)
    let t ← take [.word "return"] t
    sameLine t
    if let some t := take [.word "undefined"] t then
      return (.getter k ⟨a,none⟩,← finish t)
    let (code,t) ← expression t true
    return (.getter k ⟨a,some code⟩,← finish t)
  let (a,t) ← asyncPrefix ts
  let (k,t) ← symbol t
  let (b,t) ← block true none t
  return (.method k ⟨a,b⟩,t)

def hooks : Nat → Tokens → Option (List Hook × Tokens)
  | n,ts => do
    if let some t := take [.rc] ts then return ([],t)
    let n+1 := n | none
    let (h,t) ← hook ts
    if let some tail := take [.rc] t then return ([h],tail)
    let (rest,t) ← hooks n (← take [.comma] t)
    return (h::rest,t)

def literal (ts : Tokens) : Option (Literal × Tokens) := do
  let t ← take [.lc] ts
  if let some (x,t') := word t then
    if ["disposed","disposeReadCount"].contains x then
      let (v,t) ← constant (← take [.colon] t')
      if let some tail := take [.rc] t then return (⟨some (x,v),[]⟩,tail)
      let (hs,t) ← hooks 2 (← take [.comma] t)
      return (⟨some (x,v),hs⟩,t)
  let (hs,t) ← hooks 2 t
  return (⟨none,hs⟩,t)

def value (ts : Tokens) : Option (ValueExpr × Tokens) := do
  if let some (o,t) := literal ts then return (.fresh o,t)
  if let some (c,t) := expression ts then return (.closure c,t)
  if let some (x,t) := name ts then return (.name x,t)
  let (v,t) ← constant ts
  return (.literal v,t)

end Parse

end JsProof.Test262.ResourceEffect
