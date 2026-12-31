import Test262SmTypedFindRun
import Test262SmTypedIncludesSyntax

/-!
Read both typed-array loops. The method pair selects the direction in both scopes. The ordinary loop, typed-array errors and each ordered pair of floating probes are mandatory. Every arrow is checked for a restricted line break.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedFind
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
open SmTypedAcross (Fits)
open DataViews (Bytes)
open Objects.Iteration
open TypedArrays.Iter (rows Row Trace)
open TypedIterCore (IterKind)
open TypedArrayBrands (Entry resolve)
open SmTypedWalk (Input Checked Backed Created checkInput created input_iff)

open SmTypedMethods (Method Header Trap Ready snapshot ready trapped poison installed)
open SmTypedPoisonBuffer (trap)

open SmTypedClone (ValuesFit)
open SmTypedAcross (Returned donorTag finishAs)
open SmTypedShell (order)

open ArrayCallback (Invocation Progress Trail)
open TypedArrays.Callback (Plan Traversal)
open TypedArrayStates (callbackId)
open SmTypedData (Admitted Constructed physical construct floats selected)

open SmTypedVisits (Executed agrees Gate Wrong gate wrong execute)
open TypedCallback (name entry)
open SmTypedData (acceptsKind kind_iff)

open SmTypedMethods (Reader items)

abbrev piece := SmGeneratorSyntax.piece
abbrev scheme := SmGeneratorSyntax.scheme
abbrev lex := SmGeneratorSyntax.lex

def arrow (ts : Tokens) : Option Tokens := do
  take [.arrow] (← tight ts)

def integer : Reader Number
  | ⟨.word "NaN",_⟩::t => some (.nan,t)
  | ⟨.minus,_⟩::⟨.number n,_⟩::t => do
    guard (n ≤ 4096)
    pure (if n = 0 then .negZero else .ofInt (-Int.ofNat n),t)
  | ⟨.number n,_⟩::t => do
    guard (n ≤ 4096)
    pure (.ofNat n,t)
  | _ => none

def datum : Reader Datum
  | ⟨.word "undefined",_⟩::t => some (.undef,t)
  | ts => do
    let (n,t) ← integer ts
    pure (.number n,t)

def column (ts : Tokens) := take [.word "var",.word "arr",.eq,.word "new",
  .word "constructor",.lp] ts

def header (ts : Tokens) : Option (Bool × Tokens) := do
  let (a,t) ← textToken (← take [.word "const",.word "methods",.eq,.lb] ts)
  let (b,t) ← textToken (← take [.comma] t)
  let last := decide (a = ascii "findLast")
  guard (a = ascii (name (method last false)) ∧ b = ascii (name (method last true)))
  let t ← arrow (← take [.rb,.semi,.word "anyTypedArrayConstructors",.dot,.word "forEach",
    .lp,.word "constructor"] t)
  let t ← arrow (← take [.lc,.word "methods",.dot,.word "forEach",.lp,.word "method"] t)
  pure (last,← take [.lc] t)

def assertCall := take [.word "assert",.dot,.word "sameValue",.lp,.word "arr"]
def indexed (ts : Tokens) : Option Tokens := do
  take [.lb,.word "method",.rb] (← assertCall ts)

def strictTest (ts : Tokens) : Option (Number × Tokens) := do
  let t ← arrow (← take [.lp,.word "v"] (← indexed ts))
  let (x,t) ← integer (← take [.word "v",.same] t)
  pure (x,← take [.rp,.comma] t)

def assertThrows (ts : Tokens) : Option Tokens := do
  let t ← arrow (← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
    .lp,.rp] ts)
  take [.word "arr",.lb,.word "method",.rb] t

def invalid (ts : Tokens) : Option Tokens := do
  let t ← arrow (← take [.word "var",.word "thisValues",.eq,.lb,.word "undefined",.comma,
    .word "null",.comma,.word "true",.comma,.number 1,.comma,.str (ascii "foo"),.comma,
    .lb,.rb,.comma,.lc,.rc,.comma,.word "Symbol",.lp,.rp,.rb,.semi,
    .word "thisValues",.dot,.word "forEach",.lp,.word "thisArg"] ts)
  let t ← arrow (← take [.dot,.word "call",.lp,.word "thisArg",.comma,.lp,.rp] (← assertThrows t))
  let t ← take [.word "true",.rp,.rp,.rp,.semi] t
  let t ← take [.lp,.rp,.rp,.semi] (← assertThrows t)
  take [.lp,.number 1,.rp,.rp,.semi,.rc,.rp,.semi,.rc,.rp,.semi] (← assertThrows t)

def predicate : Reader Condition
  | ⟨.word "Number",_⟩::t => do
    pure (.nan,← take [.dot,.word "isNaN",.lp,.word "v",.rp] t)
  | ⟨.word "Object",_⟩::t => do
    let (d,t) ← datum (← take [.dot,.word "is",.lp,.word "v",.comma] t)
    pure (.same d,← take [.rp] t)
  | _ => none

def trial (last index : Bool) (ts : Tokens) : Option (Trial × Tokens) := do
  let t ← arrow (← take [.dot,.word (name (method last index)),.lp,.word "v"] (← assertCall ts))
  let (q,t) ← predicate t
  let (answer,t) ← datum (← take [.rp,.comma] t)
  pure (⟨index,q,answer⟩,← take [.rp,.semi] t)

def trials (last : Bool) : Nat → Reader (List Trial)
  | 0,t => some ([],t)
  | i+1,t => do
    let (a,t) ← trial last false t
    let (b,t) ← trial last true t
    let (rest,t) ← trials last i t
    pure (a::b::rest,t)

def parse (ts : Tokens) : Option Program := do
  let (last,t) ← header ts
  let (ns,t) ← items numberToken (← column t)
  let (message,t) ← SmTypedMethods.raising (← take [.rp,.semi,.word "Object",.dot,
    .word "defineProperty",.lp,.word "arr"] t)
  let (arity,t) ← numberToken (← take [.dot,.word "length",.comma] (← indexed (← take [.semi] t)))
  let (x,t) ← strictTest (← take [.rp,.semi] t)
  let (answer,t) ← datum t
  let (y,t) ← strictTest (← take [.rp,.semi] t)
  let (guardName,t) ← textToken (← take [.word "method",.same] t)
  let (yes,t) ← datum (← take [.word "?"] t)
  let (no,t) ← datum (← take [.colon] t)
  let t ← invalid (← take [.rp,.semi] t)
  let t ← arrow (← take [.word "anyTypedArrayConstructors",.dot,.word "filter",.lp,
    .word "isFloatConstructor",.rp,.dot,.word "forEach",.lp,.word "constructor"] t)
  let (special,t) ← items datum (← column (← take [.lc] t))
  let (tests,t) ← trials last 3 (← take [.rp,.semi] t)
  let [] ← take [.rc,.rp] t | none
  pure ⟨last,ns,message,arity,x,answer,y,guardName,yes,no,special,tests⟩

end JsProof.Test262.SmTypedFind
