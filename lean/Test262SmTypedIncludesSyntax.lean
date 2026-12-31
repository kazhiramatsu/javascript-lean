import Test262SmTypedIncludesMethod
import Test262SmGeneratorSyntax

/-!
Read a realm bridge, numeric constructor traversal, accessor descriptor, and the complete receiver matrix. The assertion message is separate from the method key because the source uses an unrelated name.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedMethods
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
open TypedArrayBrands (Entry resolve)
open SmTypedWalk (Input Checked Backed Created checkInput created input_iff)

def piece (line : Bool) (c : Char) (cs : List Char) :
    Option (JsProof.Test262.Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '/','.'::'/'::','::t => some (.symbol (.word "#dot-literal"),','::t)
  | _,_ => SmGeneratorSyntax.piece line c cs

def scheme : SmScanner.Scheme := ⟨piece,fun _ _ => rfl⟩
abbrev lex := SmScanner.lex scheme

abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

def fields (elem : Reader α) : Nat → Reader (List α)
  | 0,_ => none
  | f+1,t => do
    let (x,t) ← elem t
    if let some t := take [.comma] t then
      let (xs,t) ← fields elem f t
      return (x::xs,t)
    pure ([x],← take [.rb] t)

def items (elem : Reader α) (ts : Tokens) : Option (List α × Tokens) := do
  let t ← take [.lb] ts
  if let some t := take [.rb] t then return ([],t)
  fields elem 10 t

def rejectedCalls (m : Entry) (label : String) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "var",.word "invalidReceivers",.eq,.lb,.word "undefined",.comma,
    .word "null",.comma,.number 1,.comma,.word "false",.comma,.str [],.comma,
    .word "Symbol",.lp,.rp,.comma,.lb,.rb,.comma,.lc,.rc,.comma,.word "#dot-literal",
    .comma,.word "new",.word "Proxy",.lp,.word "new",.word "constructor",.lp,.rp,.comma,
    .lc,.rc,.rp,.rb,.semi,.word "invalidReceivers",.dot,.word "forEach",.lp,
    .word "invalidReceiver"] ts
  let t ← take [.arrow,.lc,.word "assert",.dot,.word "throws",.lp,.word "TypeError",
    .comma,.lp,.rp] (← tight t)
  let message := ascii ("Assert that " ++ label ++ " fails if this value is not a TypedArray")
  take [.arrow,.lc,.word "constructor",.dot,.word "prototype",.dot,.word m.key,
    .dot,.word "call",.lp,.word "invalidReceiver",.rp,.semi,.rc,.comma,.str message,.rp,.semi,
    .rc,.rp,.semi] (← tight t)


def metadata (m : Entry) (ts : Tokens) : Option (Nat × Tokens) := do
  let t ← take [.word "var",.word "otherGlobal",.eq,.word "$262",.dot,.word "createRealm",
    .lp,.rp,.dot,.word "global",.semi,.word "for",.lp,.word "var",.word "constructor",
    .word "of",.word "anyTypedArrayConstructors",.rp,.lc,.word "assert",.dot,
    .word "sameValue",.lp,.word "constructor",.dot,.word "prototype",.dot,.word m.key,
    .dot,.word "length",.comma] ts
  let (n,t) ← numberToken t
  pure (n,← take [.rp,.semi] t)

def foreign (m : Entry) := take [.word "var",.word m.key,.eq,.word "otherGlobal",.lb,
  .word "constructor",.dot,.word "name",.rb,.dot,.word "prototype",.dot,.word m.key,.semi]

def descriptor := take [.comma,.str (ascii "length"),.comma,.lc,.word "get",.lp,.rp,.lc,
  .word "throw"]

def raising (ts : Tokens) : Option (Text × Tokens) := do
  let t ← take [.word "new",.word "Error",.lp] (← tight (← descriptor ts))
  let (m,t) ← textToken t
  pure (m,← take [.rp,.semi,.rc,.rc,.rp] t)

end JsProof.Test262.SmTypedMethods
