import Test262HTMLDDAReflectTerms

/-! A freshly declared record, an array reset, and two independent
ordinary-target proxy scenarios. Deep comparisons admit only dense
primitive sequences and four-field data descriptor views. Excluding
negative zero there avoids replacing deepEqual's === with SameValue.
Signed zeros remain distinct for Reflect and assert.sameValue. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.HTMLDDAReflect
open Objects
open GeneratorMeta (V)
open BoundInvocation (Input)
open PrototypeGuards (consume)

def readData (ts : Input) : Option Program := do
  let t ← consume [.word "var",.word "obj",.eq,.lc,.rc,.semi] ts
  let ((v,a),t) ← invoke "x" "value" scalar t
  let (b,t) ← expect [.word "obj",.dot,.word "x"] t
  let t ← consume [.word "var",.word "desc",.eq,.word "Reflect",.dot,
    .word "getOwnPropertyDescriptor",.lp,.word "obj",.comma,stringKey "x",.rp,.semi] t
  let (value,t) ← scalar (← consume [.word "desc",.comma,.lc,.word "value",.colon] (← deep t))
  guard (v ≠ negZero ∧ value ≠ negZero)
  let (w,t) ← boolean (← consume [.comma,.word "writable",.colon] t)
  let (e,t) ← boolean (← consume [.comma,.word "enumerable",.colon] t)
  let (c,.rc::t) ← boolean (← consume [.comma,.word "configurable",.colon] t) | none
  let .str _ :: .rp :: .semi :: t ← consume [.word "var",.word "key",.eq,.word "Symbol",.lp]
    (← PrototypeGlobals.finish t) | none
  let ((y,u),t) ← field "obj" (.word "key") "value" scalar t
  let (q,[]) ← expect [.word "obj",.lb,.word "key",.rb] t | none
  return ⟨.data v y,[a,b,.descriptor (.full (.data value w e c)),u,q]⟩

def readArray (ts : Input) : Option Program := do
  let (xs,.semi::t) ← array false (← consume [.word "obj",.eq] ts) | none
  let ((n,r),t) ← invoke "length" "value" small t
  let (ys,t) ← array false (← consume [.word "obj",.comma] (← deep t))
  let [] ← PrototypeGlobals.finish t | none
  guard (n ≤ xs.length && !((xs++ys).any fun v => decide (v = negZero)))
  return ⟨.resize xs n,[r,.dense ys]⟩

def readWrite (ts : Input) : Option Program := do
  let t ← ctor (← consume [.word "obj",.eq,.lc,.rc,.semi,.word "var",.word "proxy",.eq] ts)
  let t ← trapBody (← consume [.word "obj"] t)
  let (v,t) ← scalar (← consume [.word "t",.lb,.word "id",.rb,.eq] t)
  let (result,t) ← scalar (← consume [.semi,.word "return"] t)
  let ((requested,r),t) ← field "proxy" (stringKey "prop") "value" scalar (← trapEnd t)
  let obj := [Runtime.Lexeme.word "obj",.dot,.word "prop"]
  let (got,t) ← expect obj t
  let (deleted,t) ← expect (.word "delete"::obj) t
  let (member,[]) ← expect [stringKey "prop",.word "in",.word "obj"] t | none
  return ⟨.write v result requested,[r,got,deleted,member]⟩

def readView (ts : Input) : Option Program := do
  let t ← consume [.word "obj",.eq,.lc,.rc,.semi,.word "var",.word "attributes",.eq,.lc] ts
  let (cfg,t) ← scalar (← consume [.word "configurable",.colon] t)
  let (enumVal,t) ← scalar (← consume [.comma,.word "enumerable",.colon] t)
  let (v,t) ← scalar (← consume [.comma,.word "value",.colon] t)
  let t ← ctor (← consume [.rc,.semi,.word "proxy",.eq] t)
  let t ← trapBody (← consume [.word "obj"] t)
  let (different,t) ← expect [.word "desc",.bang,.word "attributes"] t
  let (c,t) ← expect [.word "desc",.dot,.word "configurable"] t
  let (e,t) ← expect [.word "desc",.dot,.word "enumerable"] t
  let (x,t) ← expect [.word "desc",.dot,.word "value"] t
  let (w,t) ← expect [stringKey "writable",.word "in",.word "desc"] t
  let (result,t) ← scalar (← consume [.word "return"] t)
  let (r,[]) ← finish (← consume [.comma,.word "attributes",.rp]
    (← args "proxy" (stringKey "prop") (← same (← trapEnd t)))) | none
  return ⟨.attributes cfg enumVal v result,[different,c,e,x,w,r]⟩

end JsProof.Test262.HTMLDDAReflect
