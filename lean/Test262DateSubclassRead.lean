import Test262DateSubclassRun
import Test262FunctionAliasChunk
import Test262ArrayLengthRestoreRead

/-! Two fresh array literals, distinct unshadowed bindings,
a write between constructions, and three observations per call. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.DateSubclass
open JsProof.Test262.Runtime (Tokens)
open ProtoRealm.Read (take word Reader)
open EnumerateOwnFlag (localName endAssert)
open ArrayLengthRestore (same natural)

abbrev lexAll := FunctionAlias.lex

def reserved := ["Date","Object","Reflect","assert","arguments","eval","undefined","NaN","Infinity"]

def bindName (seen : List String) : Reader String := fun t => do
  let (x,t) ← localName (← take [.word "var"] t)
  guard (!seen.contains x)
  return (x,t)

def numericEnd (t : Tokens) : Option (Nat × Tokens) := do
  let (a,t) ← natural (← take [.comma] t)
  return (a,← endAssert t)

def casesOf (count ctor x : String) (inherited : Bool) : Reader Row := fun ts => do
  let (a,t) ← natural (← take [.word x,.eq,.word "Reflect",.dot,.word "construct",.lp,
    .word "Date",.comma,.lb] ts)
  let t ← same (← take [.rb,.comma,.word ctor,.rp,.semi] t)
  let (p,t) ← word (← take [.word "Object",.dot,.word "getPrototypeOf",.lp,.word x,.rp,.comma] t)
  guard (p == "Date" || p == ctor)
  let t ← endAssert (← take [.dot,.word "prototype"] t)
  let (n,t) ← numericEnd (← take [.word count] (← same t))
  let t ← same t
  let t ← if inherited then take [.word x,.dot,.word "getTime",.lp,.rp] t else
    take [.word "Date",.dot,.word "prototype",.dot,.word "getTime",.dot,.word "call",
      .lp,.word x,.rp] t
  let (e,t) ← numericEnd t
  return (⟨a,p == "Date",n,e⟩,t)

def parse (ts : Tokens) : Option Program := do
  let (n,t) ← bindName reserved ts
  let (c,t) ← bindName (n::reserved) (← take [.eq,.number 0,.semi] t)
  let t ← take [.eq,.word "function",.lp,.rp,.lc,.word n,.addEq,.number 1,.semi,.rc,.semi] t
  let (x,t) ← bindName (c::n::reserved) t
  let (a,t) ← casesOf n c x false (← take [.semi] t)
  let t ← take [.word c,.dot,.word "prototype",.eq,.word "null",.semi] t
  let (b,[]) ← casesOf n c x true t | none
  return ⟨a,b⟩

end JsProof.Test262.DateSubclass
