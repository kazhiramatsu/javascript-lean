import Test262TemporalBrandSyntax

set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalBrand
open Objects Objects.Temporal
open TemporalLex
open GeneratorMeta (ascii)
open TemporalConstruct (construct literal Literal)

namespace Read
def site (ts : Tokens) : Option (Site × Tokens) := do
  let (alias,t) ← word (← take [.word "const"] ts)
  let t ← take [.eq] t
  let desc := take [.word "Object",.dot,.word "getOwnPropertyDescriptor",.lp] t
  let (owner,t) ← family (desc.getD t)
  let t ← take [.dot,.word "prototype"] t
  let (k,t) ← if desc.isSome then do
      let (k,t) ← name (← take [.comma] t)
      pure (k,← take [.rp,.dot,.word "get"] t)
    else do word (← take [.dot] t)
  let s := Site.mk owner k desc.isSome
  guard (alias = s.binding)
  let t ← take [.semi,.word "assert",.dot,.word "sameValue",.lp,.word "typeof",
    .word alias,.comma,.str (ascii "function")] t
  return (s,← endTest t)

def field (t : Tokens) : Option ((String × Literal) × Tokens) := do
  let (k,t) ← word t
  let t ← take [.colon] t
  guard (take [.minus] t).isNone
  let (v,t) ← literal t
  return ((k,v),t)

def argument (ts : Tokens) : Option (Argument × Tokens) := do
  if let some (s,t) := string ts then return (.text s,t)
  if let some (p,t) := construct ts then return (.instanceValue p,t)
  let ((k,x),t) ← field (← take [.lc] ts)
  if let some t := take [.rc] t then return (.record k x none,t)
  let (b,t) ← field (← take [.comma] t)
  return (.record k x (some b),← take [.rc] t)

def args (ts : Tokens) : Option (Option Argument × Tokens) := do
  if let some t := take [.word "const",.word "args",.eq,.lb] ts then
    let (a,t) ← argument t
    return (some a,← take [.rb,.semi] t)
  return (none,ts)

def scalar : Reader Values.Datum
  | ⟨.js (.word "undefined"),_⟩::t => some (.undef,t)
  | ⟨.js (.word "null"),_⟩::t => some (.null,t)
  | ⟨.js (.word "true"),_⟩::t => some (.flag true,t)
  | ⟨.js (.word "false"),_⟩::t => some (.flag false,t)
  | ⟨.js (.str s),_⟩::t => some (.text s,t)
  | ⟨.js (.number n),_⟩::t => some (.number (.ofNat n),t)
  | ⟨.big n,_⟩::t => some (.big n,t)
  | _ => none

def receiver (s : Site) (ts : Tokens) : Option (Receiver × Tokens) := do
  if let some (v,t) := scalar ts then return (.scalar v,t)
  if let some t := take [.word "Symbol",.lp,.rp] ts then return (.symbol,t)
  if let some t := take [.lc,.rc] ts then return (.plain,t)
  if let some (p,t) := construct ts then return (.instanceValue p,t)
  let t ← take [.word "Temporal",.dot,.word s.owner.name] ts
  if let some t := take [.dot,.word "prototype"] t then return (.prototypeObject,t)
  return (.constructorObject,t)

def instanceCheck (s : Site) (apply : Bool) (ts : Tokens) : Option (Receiver × Tokens) := do
  let t ← arrow (← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,.lp,.rp] ts)
  let op := if apply then "apply" else "call"
  let t ← take [.word s.binding,.dot,.word op,.lp] t
  let (r,t) ← receiver s t
  let t ← if apply then take [.comma,.word "args",.rp] t else take [.rp] t
  return (r,← endTest t)

def instances (s : Site) (apply : Bool) : Nat → Tokens → Option (List Receiver)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (r,t) ← instanceCheck s apply ts
    return r::(← instances s apply n t)
end Read

def parse (ts : Tokens) : Option Program := do
  let (s,t) ← Read.site ts
  let (a,t) ← Read.args t
  return ⟨s,a,← Read.instances s a.isSome t.length t⟩

end JsProof.Test262.TemporalBrand
