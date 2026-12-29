import Test262FunctionDescriptorRun

/-! Recognize a function expression with a closed two-parameter body
or a single admitted Function body. No invocation, dynamic argument,
shadowed intrinsic, legacy caller or arguments property is allowed. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.FunctionDescriptor
open Values
open EnumerateOwnFlag (localName text endAssert)
open Assignments (ascii)
open JsProof.Test262.Runtime (Tokens Lexeme)
open ProtoRealm.Read (take name Reader)

abbrev lexAll := ProtoRealm.lexAll

def readSource (f : String) : Reader Source
  | ⟨.word "Function",_⟩::t => do
    return (.constructor,← take [.lp,.str (ascii "return 42;"),.rp,.semi] t)
  | ⟨.word "function",_⟩::t => do
    let (a,t) ← name (← take [.lp] t)
    let (b,t) ← name (← take [.comma] t)
    guard (a != b)
    let ⟨.word first,false⟩::t ← take [.rp,.lc,.word "return"] t | none
    guard (first = a)
    let ⟨.number i,_⟩::t ← take [.plus,.word b,.semi,.rc,.semi,.word f,.lb] t | none
    guard (i < 4294967295)
    let (s,t) ← text (← take [.rb,.eq] t)
    return (.expression f i s,← take [.semi] t)
  | _ => none

def assertion (d : String) : List Lexeme :=
  [.word "assert",.dot,.word "sameValue",.lp,.word d]

def readFlag (ts : Tokens) : Option (Bool × Tokens) := do
  let ⟨.comma,_⟩::⟨.word b,_⟩::t := ts | none
  guard (b == "true" || b == "false")
  return (b == "true",← endAssert t)

def readField (d f : String) (t : Tokens) : Option (Bool × Tokens) := do
  readFlag (← take (assertion d ++ [.dot,.word f]) t)

def readOwn (d k : String) (t : Tokens) : Option (Bool × Tokens) := do
  readFlag (← take (assertion d ++ [.dot,.word "hasOwnProperty",.lp,.str (ascii k),.rp]) t)

def readQuery (d : String) (ts : Tokens) : Option Query := do
  let t ← take (assertion d) ts
  if let some t := take [.comma,.word "undefined"] t then
    let [] ← endAssert t | none
    return .absent
  if let some t := take [.dot,.word "value",.comma] t then
    let (v,t) ← text t
    let [] ← endAssert t | none
    return .value v
  let (w,t) ← readField d "writable" ts
  let (e,t) ← readField d "enumerable" t
  let (c,t) ← readField d "configurable" t
  let (g,t) ← readOwn d "get" t
  let (s,[]) ← readOwn d "set" t | none
  return .flags w e c g s

def parse (ts : Tokens) : Option Program := do
  let (f,t) ← localName (← take [.word "var"] ts)
  let (s,t) ← readSource f (← take [.eq] t)
  let (d,t) ← localName (← take [.word "var"] t)
  guard (d != f)
  let (k,t) ← text (← take [.eq,.word "Object",.dot,.word "getOwnPropertyDescriptor",
    .lp,.word f,.comma] t)
  guard (k != ascii "arguments" && k != ascii "caller")
  return ⟨s,k,← readQuery d (← take [.rp,.semi] t)⟩

end JsProof.Test262.FunctionDescriptor
