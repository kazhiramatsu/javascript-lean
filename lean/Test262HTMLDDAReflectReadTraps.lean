import Test262HTMLDDAReflectTerms

set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.HTMLDDAReflect
open Objects
open GeneratorMeta (V num)
open BoundInvocation (Input)
open PrototypeGuards (consume)

def readResults (ts : Input) : Option Program := do
  let (xs,t) ← array true (← consume [.word "var",.word "falseValues",.eq] ts)
  guard (xs.any fun x => decide (x = tagged))
  let t ← ctor (← consume [.semi,.word "var",.word "value",.semi,.word "proxy",.eq] t)
  let t ← trapBody (← consume [.lc,.rc] t)
  let t ← trapEnd (← consume [.word "return",.word "value"] t)
  let t ← consume [.word "for",.lp,.word "value",.word "of",.word "falseValues",.rp,.lc] t
  let ((v,r),[.rc]) ← field "proxy" (stringKey "prop") "value" scalar t | none
  return ⟨.results xs v,List.replicate xs.length r⟩

def thrownDef (name : String) (ts : Input) : Option ((V × Reply) × Input) := do
  let (r,t) ← errorHead ts
  let t ← args "proxy" (stringKey name) t
  let (x,t) ← scalar (← consume [.comma,.lc,.word "value",.colon] t)
  return ((x,r),← PrototypeGlobals.finish (← consume [.rc,.rp] t))

def readClaim (ts : Input) : Option Program := do
  let (v,t) ← scalar (← consume [.word "obj",.eq,.word "Object",.dot,.word "freeze",.lp,
    .lc,.word "x",.colon] ts)
  let t ← ctor (← consume [.rc,.rp,.semi,.word "proxy",.eq] t)
  let t ← trapBody (← consume [.word "obj"] t)
  let (answer,t) ← scalar (← consume [.word "return"] t)
  let ((x,r),t) ← thrownDef "x" (← trapEnd t)
  let ((y,s),t) ← thrownDef "y" t
  let ((z,u),[]) ← field "proxy" (stringKey "x") "value" scalar t | none
  return ⟨.claim v answer x y z,[r,s,u]⟩

def keyMethod (name : String) (ts : Input) : Option (V × Input) := do
  let (v,.semi::.rc::t) ← scalar (← consume [.word name,.lp,.rp,.lc,.word "throw"] ts) | none
  return (v,t)

def readCoercion (ts : Input) : Option Program := do
  let t ← ctor (← consume [.word "var",.word "poison",.eq,.lp,.word "counter",.arrow] ts)
  let t ← ctor (← consume [.lc,.rc,.comma] t)
  let t ← consume [.lc,.rc,.comma,.lc,.word "get",.lp,.rp,.lc,.word "throw",
    .word "counter",.increment,.semi,.rc,.rc,.rp,.rp,.rp,.lp] t
  let (first,t) ← small t
  let t ← consume [.rp,.semi,.word "assertThrowsValue",.lp,.lp,.rp,.arrow,.lc,
    .word "Reflect",.dot,.word "defineProperty",.lp,.word "poison",.comma,.lc] t
  let (str,.comma::t) ← keyMethod "toString" t | none
  let (val,t) ← keyMethod "valueOf" t
  let (expected,t) ← scalar (← consume [.rc,.comma,.word "poison",.rp,.semi,.rc,.comma] t)
  let [] ← PrototypeGlobals.finish t | none
  return ⟨.coercion (num first) str val,[.thrown expected]⟩

end JsProof.Test262.HTMLDDAReflect
