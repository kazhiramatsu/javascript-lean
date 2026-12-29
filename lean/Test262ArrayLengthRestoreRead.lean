import Test262ArrayLengthRestoreRun
import Test262EnumerateOwnFlagRead

/-! Only fresh script bindings, dense unsigned literals, a canonical
index string, exactly one lock and one attempted length definition.
Both assertion paths read the original array after the callback. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayLengthRestore
open Objects Values
open JsProof.Test262.Runtime (Tokens)
open ProtoRealm.Read (Reader take)
open EnumerateOwnFlag (localName text endAssert)

abbrev lexAll := ProtoRealm.lexAll

def natural : Reader Nat
  | ⟨.number n,_⟩::t => do
    guard (n < 65536)
    return (n,t)
  | _ => none

def itemsAfter : Nat → Reader (List Nat)
  | 0,_ => none
  | n+1,t => do
    let (a,t) ← natural t
    match t with
    | ⟨.rb,_⟩::t => return ([a],t)
    | ⟨.comma,_⟩::t =>
      let (xs,t) ← itemsAfter n t
      return (a::xs,t)
    | _ => none

def initial (ts : Tokens) : Option (String × String × List Nat × Tokens) := do
  let (x,t) ← localName (← take [.word "var"] ts)
  match t with
  | ⟨.semi,_⟩::t =>
    let (y,t) ← localName (← take [.word "var"] t)
    let (ns,t) ← itemsAfter 16 (← take [.eq,.lb] t)
    return (y,x,ns,← take [.semi] t)
  | t =>
    let (ns,t) ← itemsAfter 16 (← take [.eq,.lb] t)
    let (y,t) ← localName (← take [.semi,.word "var"] t)
    return (x,y,ns,← take [.semi] t)

def protect (x y : String) (ts : Tokens) : Option (Nat × Tokens) := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
    .word "function",.lp,.rp,.lc,.word y,.eq,.word "Array",.dot,.word "prototype",.dot,
    .word "length",.semi,.word "Array",.dot,.word "prototype",.dot,.word "length",.eq,
    .number 0,.semi,.word "Object",.dot,.word "defineProperty",.lp,.word x,.comma] ts
  let (k,t) ← text t
  let i ← (Key.string k).arrayIndex
  guard (Assign.indexKey i = Key.string k)
  return (i,← take [.comma,.lc,.word "configurable",.colon,.word "false",.rc,.rp,.semi] t)

def change (x : String) : Reader (Bool × Nat)
  | ⟨.word "defineProperties",_⟩::t => do
    let (n,t) ← natural (← take [.lp,.word x,.comma,.lc,.word "length",.colon,.lc,
      .word "value",.colon] t)
    return ((true,n),← take [.rc,.rc,.rp,.semi] t)
  | ⟨.word "defineProperty",_⟩::t => do
    let (n,t) ← natural (← take [.lp,.word x,.comma,.str (Assignments.ascii "length"),
      .comma,.lc,.word "value",.colon] t)
    return ((false,n),← take [.rc,.rp,.semi] t)
  | _ => none

def same (ts : Tokens) := take [.word "assert",.dot,.word "sameValue",.lp] ts

def flag (d f : String) (ts : Tokens) : Option (Bool × Tokens) := do
  let t ← take [.word d,.dot,.word f,.comma] (← same ts)
  match t with
  | ⟨.word "true",_⟩::t => return (true,← endAssert t)
  | ⟨.word "false",_⟩::t => return (false,← endAssert t)
  | _ => none

def expectedAfter (x y : String) : Reader Expected
  | ⟨.word "var",_⟩::t => do
    let (d,t) ← localName t
    guard (d != x && d != y)
    let t ← take [.eq,.word "Object",.dot,.word "getOwnPropertyDescriptor",.lp,.word x,
      .comma,.str (Assignments.ascii "length"),.rp,.semi] t
    let (n,t) ← natural (← take [.word d,.dot,.word "value",.comma] (← same t))
    let t ← endAssert (← take [.word "assert",.lp,.word d,.dot,.word "writable"] (← endAssert t))
    let (e,t) ← flag d "enumerable" t
    let (c,t) ← flag d "configurable" t
    return (.copied n e c,t)
  | t => do
    let (n,t) ← natural (← take [.word x,.dot,.word "length",.comma] (← same t))
    let (p,t) ← natural (← take [.word "Array",.dot,.word "prototype",.dot,
      .word "length",.comma] (← same (← endAssert t)))
    return (.direct n p,← endAssert t)

def parse (ts : Tokens) : Option Program := do
  let (x,y,ns,t) ← initial ts
  guard (x != y && x != "arguments" && y != "arguments")
  let (i,t) ← protect x y t
  let ((many,n),t) ← change x (← take [.word "Object",.dot] t)
  let (e,[]) ← expectedAfter x y (← endAssert (← take [.rc] t)) | none
  return ⟨ns,i,n,many,e⟩

end JsProof.Test262.ArrayLengthRestore
