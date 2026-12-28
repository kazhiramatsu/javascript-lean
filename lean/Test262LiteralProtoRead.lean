import Test262LiteralProtoRealm

/-!
Only the plain colon form in a non-JSON object initializer may set the prototype. The repeated form requires exactly one such setter, keeps near-miss spellings distinct, and checks the no-line-terminator restriction following async.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LiteralProto
abbrev Tokens := Runtime.Tokens

def lex := LiteralMethod.lex

namespace Read

open LiteralMethod.Read (take text number result same close whole arrowless)
open GeneratorMeta (ascii)

def afterNoLine : Tokens → Option Tokens
  | ⟨x,false⟩::t => some (⟨x,false⟩::t)
  | _ => none

def method (gen : Bool) (t : Tokens) : Option Tokens := do
  let t ← if gen then take [.star] t else some t
  take [.word "__proto__",.lp,.rp,.lc,.rc,.comma] t

def asyncMethod (gen : Bool) (t : Tokens) : Option Tokens := do
  method gen (← afterNoLine (← take [.word "async"] t))

def descCall (label : String) (t : Tokens) : Option (Nat × Tokens) := do
  result (← take [.word "desc",.dot,.word label,.lp,.rp] (← same t))

def repeated (t : Tokens) : Option Program := do
  let t ← take [.word "var",.word "obj",.eq,.lc] t
  let t ← take [.word "__proto__",.colon,.word "null",.comma,
    .word "__proto_",.colon,.word "null",.comma,.word "__proto",.colon,.word "null",.comma] t
  let t ← take [.word "_proto__",.colon,.word "null",.comma,.word "proto__",.colon,.word "null",
    .comma,.lb,.str proto,.rb,.colon,.word "null",.comma] t
  let t ← asyncMethod true (← asyncMethod false (← method true (← method false t)))
  let t ← take [.word "get",.word "__proto__",.lp,.rp,.lc] t
  let (g,t) ← number (← arrowless t)
  let t ← take [.semi,.rc,.comma,.word "set",.word "__proto__",.lp,.word "_",.rp,.lc] t
  let (s,t) ← number (← arrowless t)
  let t ← take [.semi,.rc,.rc,.semi,.word "var",.word "desc",.eq,.word "Object",.dot,
    .word "getOwnPropertyDescriptor",.lp,.word "obj",.comma,.str proto,.rp,.semi] t
  let (x,t) ← descCall "get" t
  let (y,t) ← descCall "set" t
  whole (.repeated g s x y) t

def poisoning (t : Tokens) : Option Program := do
  let t ← take [.word "set",.colon,.word "function",.lp,.rp,.lc,.word "throw"] t
  let (msg,t) ← text (← take [.word "new",.word "Test262Error",.lp] (← afterNoLine t))
  let t ← take [.rp,.semi,.rc,.comma,.rc,.rp,.semi,.word "var",.word "proto",.eq,.lc,.rc,.semi] t
  let t ← take [.word "var",.word "object",.eq,.lc,.word "__proto__",.colon,.word "proto",.rc,.semi] t
  let t ← take [.word "assert",.lp,.bang,.word "object",.dot,.word "hasOwnProperty",
    .lp,.str proto,.rp] t
  let t ← take [.word "Object",.dot,.word "getPrototypeOf",.lp,.word "object",.rp,
    .comma,.word "proto"] (← same (← close t))
  whole (.poison msg) (← close t)

def readonly (hasFirst : Bool) (t : Tokens) : Option Program := do
  let name := if hasFirst then "prop2" else "prop"
  let (old,t) ← number (← take [.word "value",.colon] t)
  let t ← take [.comma,.word "writable",.colon,.word "false",.comma,.word "configurable",.colon,
    .word "true",.rc,.rp,.semi,.word "var",.word "obj",.eq,.lc] t
  let (first,t) ← if hasFirst then do
      let (n,t) ← number (← take [.word "prop1",.colon] t)
      pure (some n,← take [.comma] t)
    else some (none,t)
  let (v,t) ← number (← take [.word name,.colon] t)
  let t ← take [.rc,.semi,.word "assert",.lp,.word "obj",.dot,.word "hasOwnProperty",
    .lp,.str (ascii name),.rp] t
  let t ← close t
  if hasFirst then whole (.readonly old first v none) t
  else do
    let (n,t) ← result (← take [.word "obj",.dot,.word name] (← same t))
    whole (.readonly old first v (some n)) t

def setup (t : Tokens) : Option Program := do
  let t ← take [.word "Object",.dot,.word "defineProperty",.lp,.word "Object",.dot,
    .word "prototype",.comma] t
  let (k,t) ← text t
  let t ← take [.comma,.lc] t
  if k = proto then poisoning t
  else if k = ascii "prop" then readonly false t
  else if k = ascii "prop2" then readonly true t
  else none

end Read

def parse (t : Tokens) : Option Program :=
  match t with
  | ⟨.word "Object",_⟩::_ => Read.setup t
  | ⟨.word "var",_⟩::_ => Read.repeated t
  | _ => none

end JsProof.Test262.LiteralProto
