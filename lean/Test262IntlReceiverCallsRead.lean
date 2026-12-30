import Test262IntlReceiverCallsLex

/-!
Preserve the line restriction before each arrow. Direct access
to an uninitialized prototype has a different evaluation order from
reading a descriptor and calling its getter with a receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlReceiverCalls
open Values Objects


open Intl.Options (ascii)
open PromiseMethod (take Reader)
namespace Read

def arrow : Tokens → Option Tokens
  | ⟨.arrow,false⟩::rest => some rest
  | _ => none

def completed (ts : Tokens) : Option Unit := do
  guard (ts.isEmpty)

def quick (a : API) (ts : Tokens) : Option Program := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,.lp,.rp] ts
  let t ← method a (← arrow t)
  let t ← if a = .collate then do
      let ⟨.lp,_⟩::⟨.str _,_⟩::⟨.comma,_⟩::⟨.str _,_⟩::t := t | none
      pure t
    else take [.lp,.number 0] t
  let ⟨.str _,_⟩::t ← take [.rp,.comma] t | none
  completed (← take [.rp,.semi] t)
  return .getter a

def descriptor (a : API) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "Object",.dot,.word "getOwnPropertyDescriptor",.lp] ts
  let t ← take (prefixOf a) t
  take [.comma,.str (ascii a.name),.rp,.dot,.word "get"] t

def item (ts : Tokens) : Option (Target × Tokens) := do
  if let some u := scalar ts then return u
  if let some t := take [.lb,.rb] ts then return (.array,t)
  if let some t := take [.lc,.rc] ts then return (.literal,t)
  return (.symbol,← take [.word "Symbol",.lp,.rp] ts)

def elements : Nat → Reader (List Target)
  | 0,_ => none
  | n+1,ts => do
    let (x,t) ← item ts
    if let some tail := take [.rb,.semi] t then return ([x],tail)
    let (ys,rest) ← elements n (← take [.comma] t)
    guard ((x ≠ .array ∧ x ≠ .literal ∧ x ≠ .symbol) ∨ ys.any (fun y => decide (x = y)) = false)
    return (x::ys,rest)

def targets (decl : String) : Reader (List Target) := fun ts => do
  let t ← take [.word decl,.word "invalidTargets",.eq,.lb] ts
  elements t.length t

def single (a : API) (ts : Tokens) : Option Program := do
  let (xs,t) ← targets "const" ts
  let t ← take [.word "const",.word "fn",.eq] t
  let t ← if a.getter then descriptor a t else method a t
  let t ← take [.semi,.word "invalidTargets",.dot,.word "forEach",.lp,.word "target"] t
  let t ← take [.lc,.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,.lp,.rp] (← arrow t)
  let t ← take [.word "fn",.dot,.word "call",.lp,.word "target",.rp,.comma,.word (marker a),
    .rp,.semi,.rc,.rp,.semi] (← arrow t)
  completed t
  return .single a xs

def nested (a b : API) (ts : Tokens) : Option Program := do
  let t ← take [.word "var",.word "functions",.eq,.lc,.str (ascii (label a)),.colon] ts
  let t ← take [.comma,.word "resolvedOptions",.colon] (← descriptor a t)
  let (xs,t) ← targets "var" (← take [.rc,.semi] (← method b t))
  let t ← take [.word "Object",.dot,.word "getOwnPropertyNames",.lp,.word "functions",.rp,
    .dot,.word "forEach",.lp,.word "function",.lp,.word "functionName",.rp,.lc] t
  let t ← take [.word "var",.word "f",.eq,.word "functions",.lb,.word "functionName",.rb,.semi,
    .word "invalidTargets",.dot,.word "forEach",.lp,.word "function",.lp,.word "target",.rp,.lc] t
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
    .word "function",.lp,.rp,.lc,.word "f",.dot,.word "call",.lp,.word "target",.rp,.semi,.rc,.comma] t
  let t ← take [.str (ascii "Calling "),.plus,.word "functionName",.plus,.str (ascii " on "),
    .plus,.word "target",.plus,.str (ascii " was not rejected."),.rp,.semi,
    .rc,.rp,.semi,.rc,.rp,.semi] t
  completed t
  return .nested a b xs
end Read

def parse (ts : Tokens) : Option Program :=
  Read.direct ts <|> Read.quick .collate ts <|> Read.quick .dateFormat ts <|>
  Read.quick .numberFormat ts <|> Read.nested .collate .collateResult ts <|>
  Read.nested .dateFormat .dateResult ts <|> Read.single .numberFormat ts <|>
  Read.single .numberParts ts <|> Read.single .numberResult ts
end JsProof.Test262.IntlReceiverCalls
