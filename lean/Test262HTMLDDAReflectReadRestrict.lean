import Test262HTMLDDAReflectTerms

set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.HTMLDDAReflect
open Objects
open GeneratorMeta (V)
open BoundInvocation (Input Reader)
open PrototypeGuards (consume)

def invalid (omitted : Bool) (ts : Input) : Option (Reply × Input) := do
  let (r,t) ← errorHead ts
  let t ← args "obj" (stringKey "y") t
  let t ← if omitted then pure t else consume [.comma,.word "attributes"] t
  return (r,← PrototypeGlobals.finish (← consume [.rp] t))

def readPrimitives (ts : Input) : Option Program := do
  let (a,t) ← invalid true ts
  let (b,[.rc]) ← invalid false (← consume [.word "for",.lp,.word "var",.word "attributes",
    .word "of",.word "SOME_PRIMITIVE_VALUES",.rp,.lc] t) | none
  return ⟨.primitives,[a,b]⟩

def closeObject (ts : Input) :=
  consume [.word "obj",.eq,.word "Object",.dot,.word "preventExtensions",.lp] ts

def readExtensions (ts : Input) : Option Program := do
  let t ← consume [.lc,.rc,.rp,.semi] (← closeObject ts)
  let ((a,r),t) ← invoke "prop" "value" scalar t
  let (p,t) ← scalar (← consume [.word "Object",.dot,.word "create",.lp,.lc,
    stringKey "prop",.colon] (← closeObject t))
  let ((b,s),[]) ← invoke "prop" "value" scalar (← consume [.rc,.rp,.rp,.semi] t) | none
  return ⟨.extensions a p b,[r,s]⟩

def readConfigure (ts : Input) : Option Program := do
  let (x,t) ← freezeInit ts
  let ((v,r),[]) ← invoke "prop" "configurable" boolean t | none
  return ⟨.configure x v,[r]⟩

def initialField (k b : String) (ts : Input) : Option (V × Input) := do
  let (v,.rc::.comma::t) ← scalar (← consume [.word k,.colon,.lc,.word "enumerable",.colon,
    .word b,.comma,.word "configurable",.colon,.word "false",.comma,.word "value",.colon] ts)
    | none
  return (v,t)

def readEnumerable (ts : Input) : Option Program := do
  let t ← consume [.word "obj",.eq,.word "Object",.dot,.word "freeze",.lp,.word "Object",
    .dot,.word "defineProperties",.lp,.lc,.rc,.comma,.lc] ts
  let (x,t) ← initialField "x" "true" t
  let (y,t) ← initialField "y" "false" t
  let ((a,r),t) ← invoke "x" "enumerable" boolean (← consume [.rc,.rp,.rp,.semi] t)
  let ((b,s),[]) ← invoke "y" "enumerable" boolean t | none
  return ⟨.enumerate x y a b,[r,s]⟩

def getterBody (ts : Input) : Option Input := do
  let (_,.semi::.rc::t) ← scalar (← consume [.lp,.rp,.lc,.word "return"] ts) | none
  return t

def readExchange (ts : Input) : Option Program := do
  let (x,t) ← scalar (← consume [.word "obj",.eq,.word "Object",.dot,.word "seal",.lp,
    .lc,.word "x",.colon] ts)
  let t ← getterBody (← consume [.comma,.word "get",.word "y"] t)
  let t ← args "obj" (stringKey "x") (← same (← consume [.rc,.rp,.semi] t))
  let t ← getterBody (← consume [.comma,.lc,.word "get"] t)
  let (r,t) ← finish (← consume [.rc,.rp] t)
  let ((y,s),[]) ← invoke "y" "value" scalar t | none
  return ⟨.exchange x y,[r,s]⟩

def readWritable (ts : Input) : Option Program := do
  let (x,t) ← freezeInit ts
  let ((a,r),t) ← invoke "prop" "writable" boolean t
  let ((b,s),[]) ← invoke "prop" "writable" boolean t | none
  return ⟨.writable x a b,[r,s]⟩

def readNumeric (ts : Input) : Option Program := do
  let (x,t) ← freezeInit ts
  let ((a,r),t) ← invoke "prop" "value" scalar t
  let ((b,s),[]) ← invoke "prop" "value" scalar t | none
  return ⟨.numeric x a b,[r,s]⟩

def accessor : Reader ObjectId
  | .word "g" :: t => some (fnA,t)
  | .word "s" :: t => some (fnB,t)
  | _ => none

def readFunctions (ts : Input) : Option Program := do
  let t ← consume [.word "function",.word "g",.lp,.rp,.lc,.rc,
    .word "function",.word "s",.lp,.word "x",.rp,.lc,.rc,.word "obj",.eq,.lc,.rc,.semi] ts
  let t ← consume [.word "Object",.dot,.word "defineProperty",.lp,.word "obj",.comma,
    stringKey "prop",.comma,.lc,.word "get",.colon,.word "g",.comma,.word "set",.colon,
    .word "s",.comma,.word "configurable",.colon,.word "false",.rc,.rp,.semi] t
  let ((a,r),t) ← invoke "prop" "get" accessor t
  let ((b,s),t) ← invoke "prop" "get" accessor t
  let ((c,u),t) ← invoke "prop" "set" accessor t
  let ((d,v),[]) ← invoke "prop" "set" accessor t | none
  return ⟨.functions a b c d,[r,s,u,v]⟩

end JsProof.Test262.HTMLDDAReflect
