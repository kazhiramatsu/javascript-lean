import Test262IntlFallbackSyntax

/-!
Fixed lexical names prevent shadowing of all built-ins. Both realm
scripts must parse in full, including the completion-producing final
expression. Property attributes are checked in their original order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlFallback
open Values Objects


open Intl.Legacy (Family)
open PromiseMethod (take sameLine message)
namespace Read

def predicate (name : String) : PromiseMethod.Reader Text := fun ts => do
  let ⟨.arrow,false⟩::t ← take [.lp,.lp,.word name,.rp] ts | none
  let ⟨.str label,_⟩::t ← take [.word name,.dot,.word "description",.same] t | none
  return (label,← take [.rp] t)

def proxy (f : Family) (ts : Tokens) : Option Program := do
  let t ← take [.word "symbol",.eq,.word "null",.semi,.word "let",.word "proxy",.eq,
    .word "new",.word "Proxy",.lp,.word "newObject",.comma,.lc,.word "get",.lp,
    .word "target",.comma,.word "property",.rp,.lc,.word "symbol",.eq,.word "property",
    .semi,.word "return"] ts
  guard (sameLine t)
  let (g,t) ← family (← take [.word "target",.lb,.word "property",.rb,.semi,.rc,.rc,.rp,.semi] t)
  guard (f = g)
  let ⟨.str kind,_⟩::t ← take [.dot,.word "prototype",.dot,.word "resolvedOptions",.dot,
    .word "call",.lp,.word "proxy",.rp,.semi,.word "assert",.dot,.word "sameValue",.lp,
    .word "typeof",.word "symbol",.comma] t | none
  let ⟨.str label,_⟩::t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "symbol",.dot,
    .word "description",.comma] (← message t) | none
  let [] ← message t | none
  return ⟨f,.proxy kind,label⟩

def branded (ts : Tokens) : Option Program := do
  let (f,t) ← family (← take [.word "object",.eq,.word "new"] ts)
  let (g,t) ← family (← take [.lp,.rp,.semi,.word "let",.word "newObject",.eq] t)
  guard (f = g)
  let t ← take [.dot,.word "call",.lp,.word "object",.rp,.semi,.word "let"] t
  if let ⟨.word "symbol",_⟩ :: _ := t then return ← proxy f t
  let (label,t) ← predicate "symbol" (← take [.word "symbols",.eq,.word "Object",.dot,
    .word "getOwnPropertySymbols",.lp,.word "newObject",.rp,.semi,.word "assert",.lp,
    .word "symbols",.dot,.word "some"] t)
  let [] ← message t | none
  return ⟨f,.someKey,label⟩

def properties (name : String) (assign : Bool) : PromiseMethod.Reader Text := fun ts => do
  let t ← take [.word "const",.word "symbolProps",.eq,.word "Object",.dot,
    .word "getOwnPropertySymbols",.lp,.word name,.rp,.semi] ts
  let t ← if assign then take [.word "const",.word "fallbackSymbol",.eq] t else some t
  let (label,t) ← predicate "sym" (← take [.word "symbolProps",.dot,.word "find"] t)
  return (label,← take [.semi] t)

def fallback : Family → String
  | .date => "fallbackDTF"
  | .number => "fallbackNF"

def details (ts : Tokens) : Option Program := do
  let (f,t) ← family (← take [.word "object",.eq,.word "Object",.dot,.word "create",.lp] ts)
  let name := fallback f
  let (g,t) ← family (← take [.dot,.word "prototype",.rp,.semi,.word "const",.word name,.eq] t)
  guard (g = f)
  let t ← message (← take [.dot,.word "call",.lp,.word "object",.rp,.semi,.word "assert",.dot,
    .word "sameValue",.lp,.word "object",.comma,.word name] t)
  let (label,t) ← properties name true t
  let (g,t) ← family (← take [.word "assert",.lp,.word name,.lb,.word "fallbackSymbol",.rb,
    .word "instanceof"] t)
  guard (g = f)
  let ⟨.str _,_⟩::t ← take [.word "verifyProperty",.lp,.word name,.comma,.word "fallbackSymbol",
    .comma,.lc,.word "writable",.colon,.word "false",.comma,.word "enumerable",.colon,
    .word "false",.comma,.word "configurable",.colon,.word "false",.rc,.comma,.lc,
    .word "label",.colon] (← message t) | none
  let [] ← take [.rc,.rp,.semi] t | none
  return ⟨f,.details,label⟩

def inspect (assign : Bool) : PromiseMethod.Reader Text := fun ts => do
  let (.date,t) ← family (← take [.word "const",.word "fallbackDTF",.eq] ts) | none
  let (.date,t) ← family (← take [.dot,.word "call",.lp,.word "Object",.dot,.word "create",.lp] t)
    | none
  properties "fallbackDTF" assign (← take [.dot,.word "prototype",.rp,.rp,.semi] t)

def different (a b : String) (ts : Tokens) :=
  (take [.word "assert",.dot,.word "notSameValue",.lp,.word a,.comma,.word b] ts).bind message

def realms (ts : Tokens) : Option Program := do
  let (label,t) ← inspect true ts
  let t ← different "fallbackSymbol" "undefined" t
  if t.isEmpty then return ⟨.date,.present,label⟩
  let ⟨.str script,_⟩::t ← take [.word "const",.word "other",.eq,.word "$262",.dot,
    .word "createRealm",.lp,.rp,.semi,.word "const",.word "otherFallbackSymbol",.eq,
    .word "other",.dot,.word "evalScript",.lp,.word "#source"] t | none
  let inner ← PromiseMethod.scan (script.length+1) false (script.map Char.ofNat)
  let (other,[]) ← inspect false inner | none
  let t ← different "otherFallbackSymbol" "undefined" (← take [.rp,.semi] t)
  let [] ← different "fallbackSymbol" "otherFallbackSymbol" t | none
  return ⟨.date,.distinct other,label⟩

end Read

def parse : Tokens → Option Program
  | ⟨.word "let",_⟩::t => Read.branded t
  | ⟨.word "const",_⟩::⟨.word "object",x⟩::t => Read.details (⟨.word "object",x⟩::t)
  | t => Read.realms t

end JsProof.Test262.IntlFallback
