import Test262SmTypedEndLoop
import Test262SmGeneratorSyntax

/-!
Validate the exact call order before and after every transfer. The pair list is generated from the same four routes as the execution proof. A missing semicolon after the next member requires an actual line terminator before the loop.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedEnd
open Objects
open Values (Number Datum Text)
open GeneratorMeta (flag key num V unpack repack guarded fn hidden ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open TypedArrayStates (target targetId bufferId)
open TypedArrays (Element Witness)
open TypedArrayIndex (Snapshot)
open FunctionNew (Store deny)
open ByteConversions (Column atIndex)
open SmTypedSeries (cell)
open SmTypedDense (blank)
open SmTypedSet (config live)
open SmTypedShell (Ctor roster)
open SmTypedClone (numeric Each each_iff Accepted Holds record)
open SmTypedAcross (source Fits)
open DataViews (Bytes)
open Objects.Iteration
open TypedArrays.Iter (rows Row Trace)
open TypedIterCore (IterKind)
open TypedIterCore (projected bytes access Next start)
open IteratorIndexed (initial layout)
open SmTypedSeries (view)
open SmTypedClone (ValuesFit)
open SmTypedSet (bytesOf)

abbrev lex := SmGeneratorSyntax.lex
abbrev piece := SmGeneratorSyntax.piece
abbrev scheme := SmGeneratorSyntax.scheme

def comparison (field : String) := take [.word "assert",.dot,.word "sameValue",.lp,
  .word "actual",.dot,.word field,.comma,.word "expected",.dot,.word field,.rp,.semi]

def prelude (ts : Tokens) : Option Tokens := do
  let t ← take [.word "function",.word "checkResult",.lp,.word "actual",.comma,
    .word "expected",.rp,.lc] ts
  let t ← comparison "done" (← comparison "value" t)
  let t ← take [.rc,.word "var",.word "iteratorFunction",.eq,.word "Uint8Array",.dot,
    .word "prototype",.lb,.word "Symbol",.dot,.word "iterator",.rb,.semi,
    .word "var",.word "thisGlobal",.eq,.word "this",.semi,
    .word "var",.word "otherGlobal",.eq,.word "$262",.dot,.word "createRealm",.lp,.rp,
    .dot,.word "global",.semi,.word "var",.word "thisNext",.eq,.word "new",.word "Uint8Array",
    .lp,.rp,.lb,.word "Symbol",.dot,.word "iterator",.rb,.lp,.rp,.dot,.word "next"] t
  take [.word "for",.lp,.word "const",.word "constructor",.word "of",.word "typedArrayConstructors",
    .rp,.lc,.word "assert",.dot,.word "sameValue",.lp,.word "new",.word "constructor",.lp,.rp,
    .lb,.word "Symbol",.dot,.word "iterator",.rb,.lp,.rp,.dot,.word "next",.comma,.word "thisNext",
    .rp,.semi,.word "var",.word "globals",.eq,.lb] (← AsyncFromSync.finish t)

def globalName (remote : Bool) := Lexeme.word (if remote then "otherGlobal" else "thisGlobal")
def pairs : List Route → Tokens → Option Tokens
  | [],ts => take [.rb,.semi] ts
  | r::rs,ts => do
    let t ← take [.lb,globalName r.arrayOther,.comma,globalName r.bufferOther,.rb,.comma] ts
    pairs rs t

def iteration (ts : Tokens) : Option (Nat × Nat × Nat × Tokens) := do
  let t ← take [.word "for",.lp,.word "const",.lb,.word "arrayGlobal",.comma,
    .word "bufferGlobal",.rb,.word "of",.word "globals",.rp,.lc,
    .word "var",.word "arr",.comma,.word "buffer",.comma,.word "iterator",.semi,
    .word "function",.word "arrayBufferIterator",.lp,.rp,.lc,.word "var",
    .word "byteLength",.eq] ts
  let (n,t) ← numberToken t
  let t ← take [.star,.word "constructor",.dot,.word "BYTES_PER_ELEMENT",.semi,.word "var",
    .word "buf",.eq,.word "new",.word "bufferGlobal",.dot,.word "ArrayBuffer",.lp,
    .word "byteLength",.rp,.semi,.word "var",.word "tarray",.eq,.word "new",.word "arrayGlobal",
    .lb,.word "constructor",.dot,.word "name",.rb,.lp,.word "buf",.rp,.semi] t
  let (a,t) ← numberToken (← take [.word "tarray",.lb,.number 0,.rb,.eq] t)
  let (b,t) ← numberToken (← take [.semi,.word "tarray",.lb,.number 1,.rb,.eq] t)
  let t ← tight (← take [.semi,.word "return"] t)
  pure (n,a,b,← take [.lb,.word "tarray",.comma,.word "buf",.comma,.word "Reflect",.dot,
    .word "apply",.lp,.word "iteratorFunction",.comma,.word "tarray",.comma,.lb,.rb,.rp,
    .rb,.semi,.rc] t)

def again := take [.lb,.word "arr",.comma,.word "buffer",.comma,.word "iterator",.rb,.eq,
  .word "arrayBufferIterator",.lp,.rp,.semi]

def detach := take [.word "bufferGlobal",.dot,.word "$262",.dot,.word "detachArrayBuffer",
  .lp,.word "buffer",.rp,.semi]

def invoke := take [.word "thisNext",.dot,.word "call",.lp,.word "iterator",.rp]

def checked (ts : Tokens) : Option (Expect × Tokens) := do
  let t ← invoke (← take [.word "checkResult",.lp] ts)
  let t ← take [.comma,.lc,.word "value",.colon] t
  let (v,t) ← if let some t := take [.word "undefined"] t then pure (none,t)
    else do
      let (n,t) ← numberToken t
      pure (some n,t)
  let (b,t) ← AsyncFromSync.booleanToken (← take [.comma,.word "done",.colon] t)
  pure (⟨v,b⟩,← take [.rc,.rp,.semi] t)

def interrupted (ts : Tokens) : Option Tokens := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,.lp,.rp] ts
  let t ← invoke (← take [.arrow] (← tight t))
  take [.rp,.semi] t

def parse (ts : Tokens) : Option Program := do
  let (n,x,y,t) ← iteration (← pairs routes (← prelude ts))
  let (a,t) ← checked (← again t)
  let (b,t) ← checked t
  let (c,t) ← checked t
  let (d,t) ← checked (← detach t)
  let (e,t) ← checked (← again t)
  let (f,t) ← checked t
  let (g,t) ← checked (← again (← interrupted (← detach t)))
  let [] ← take [.rc,.rc] (← interrupted (← detach t)) | none
  pure ⟨n,x,y,[a,b,c,d],[e,f],[g]⟩

end JsProof.Test262.SmTypedEnd
