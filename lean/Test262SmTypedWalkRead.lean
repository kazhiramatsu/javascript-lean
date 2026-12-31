import Test262SmTypedWalkRun
import Test262SmGeneratorSyntax

/-!
Consume each call and assertion including both realm directions and the terminal result. The regular expression is the exact dot literal in the receiver list and spread requires three adjacent dots. Both arrow parameters are subject to the line restriction.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedWalk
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

def piece (line : Bool) (c : Char) (cs : List Char) :
    Option (JsProof.Test262.Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '.','.'::'.'::t => some (.symbol (.word "..."),t)
  | '/','.'::'/'::','::t => some (.symbol (.word "#dot-literal"),','::t)
  | _,_ => SmGeneratorSyntax.piece line c cs

def scheme : SmScanner.Scheme := ⟨piece,fun _ _ => rfl⟩
abbrev lex := SmScanner.lex scheme

abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

def kind : Reader Indexed.Kind
  | ⟨.word "entries",_⟩::t => some (.entry,t)
  | ⟨.word "keys",_⟩::t => some (.key,t)
  | ⟨.word "values",_⟩::t => some (.value,t)
  | _ => none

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

def input : Reader Input
  | ⟨.lp,_⟩::t => do
    if let some (xs,t) := items numberToken t then
      return (.literal xs,← take [.rp] t)
    let (n,t) ← numberToken t
    pure (.direct n,← take [.rp] t)
  | _ => none

def row (k : Indexed.Kind) (remote : Bool) (ts : Tokens) : Option (Row × Tokens) := do
  if k = .entry then
    let t ← take (if remote then [.word "new",.word "otherGlobal",.dot,.word "Array",.lp]
      else [.lb]) ts
    let (i,t) ← numberToken t
    let (v,t) ← numberToken (← take [.comma] t)
    return (.pair i (cell v),← take [if remote then .rp else .rb] t)
  let (v,t) ← numberToken ts
  pure (.single (cell v),t)

def metadata (ts : Tokens) : Option (Indexed.Kind × Nat × Text × Tokens) := do
  let t ← take [.word "var",.word "otherGlobal",.eq,.word "$262",.dot,.word "createRealm",
    .lp,.rp,.dot,.word "global",.semi,.word "for",.lp,.word "var",.word "constructor",
    .word "of",.word "anyTypedArrayConstructors",.rp,.lc,.word "assert",.dot,
    .word "sameValue",.lp,.word "constructor",.dot,.word "prototype",.dot] ts
  let (k,t) ← kind t
  let (n,t) ← numberToken (← take [.dot,.word "length",.comma] t)
  let (name,t) ← textToken (← take [.rp,.semi,.word "assert",.dot,.word "sameValue",
    .lp,.word "constructor",.dot,.word "prototype",.dot,.word (label k),.dot,.word "name",.comma] t)
  let t ← take [.rp,.semi] t
  if k = .value then
    return (k,n,name,← take [.word "assert",.dot,.word "sameValue",.lp,.word "constructor",
      .dot,.word "prototype",.dot,.word "values",.comma,.word "constructor",.dot,.word "prototype",
      .lb,.word "Symbol",.dot,.word "iterator",.rb,.rp,.semi] t)
  pure (k,n,name,t)

def spread (k : Indexed.Kind) (remote : Bool) (ts : Tokens) : Option (Sample × Tokens) := do
  let t ← take [.word "assert",.dot,.word "deepEqual",.lp,.lb,.word "..."] ts
  let t ← if remote then take [.word (label k),.dot,.word "call",.lp] t else pure t
  let (a,t) ← input (← take [.word "new",.word "constructor"] t)
  let t ← take (if remote then [.rp] else [.dot,.word (label k),.lp,.rp]) t
  let (items,t) ← items (row k remote) (← take [.rb,.comma] t)
  pure (⟨a,items⟩,← take [.rp,.semi] t)

def next := take [.word "assert",.dot,.word "deepEqual",.lp,.word "iterator",.dot,
    .word "next",.lp,.rp,.comma,.lc,.word "value",.colon]

def step (k : Indexed.Kind) (ts : Tokens) : Option (Row × Tokens) := do
  let (x,t) ← row k false (← next ts)
  pure (x,← take [.comma,.word "done",.colon,.word "false",.rc,.rp,.semi] t)

def direct (k : Indexed.Kind) (ts : Tokens) : Option (Sample × Tokens) := do
  let (a,t) ← input (← take [.word "var",.word "arr",.eq,.word "new",.word "constructor"] ts)
  let t ← take [.semi,.word "var",.word "iterator",.eq,.word "arr",.dot,.word (label k),
    .lp,.rp,.semi] t
  let (x,t) ← step k t
  let (y,t) ← step k t
  let (z,t) ← step k t
  let t ← take [.word "undefined",.comma,.word "done",.colon,.word "true",.rc,.rp,.semi] (← next t)
  pure (⟨a,[x,y,z]⟩,t)

def across (k : Indexed.Kind) (ts : Tokens) : Option (Sample × Input × Text × Tokens) := do
  let t ← take [.word "var",.word (label k),.eq,.word "otherGlobal",.lb,
    .word "constructor",.dot,.word "name",.rb,.dot,.word "prototype",.dot,.word (label k),.semi] ts
  let (outbound,t) ← spread k true t
  let (inbound,t) ← input (← take [.word "arr",.eq,.word "new",.lp,.word "otherGlobal",
    .lb,.word "constructor",.dot,.word "name",.rb,.rp] t)
  let (text,t) ← textToken (← take [.semi,.word "assert",.dot,.word "sameValue",.lp,
    .lb,.word "...",.word "constructor",.dot,.word "prototype",.dot,.word (label k),
    .dot,.word "call",.lp,.word "arr",.rp,.rb,.dot,.word "toString",.lp,.rp,.comma] t)
  pure (outbound,inbound,text,← take [.rp,.semi] t)

def rejectedCalls (k : Indexed.Kind) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "var",.word "invalidReceivers",.eq,.lb,.word "undefined",.comma,
    .word "null",.comma,.number 1,.comma,.word "false",.comma,.str [],.comma,
    .word "Symbol",.lp,.rp,.comma,.lb,.rb,.comma,.lc,.rc,.comma,.word "#dot-literal",
    .comma,.word "new",.word "Proxy",.lp,.word "new",.word "constructor",.lp,.rp,.comma,
    .lc,.rc,.rp,.rb,.semi,.word "invalidReceivers",.dot,.word "forEach",.lp,
    .word "invalidReceiver"] ts
  let t ← take [.arrow,.lc,.word "assert",.dot,.word "throws",.lp,.word "TypeError",
    .comma,.lp,.rp] (← tight t)
  let message := ascii ("Assert that " ++ label k ++ " fails if this value is not a TypedArray")
  take [.arrow,.lc,.word "constructor",.dot,.word "prototype",.dot,.word (label k),
    .dot,.word "call",.lp,.word "invalidReceiver",.rp,.semi,.rc,.comma,.str message,.rp,.semi,
    .rc,.rp,.semi,.rc] (← tight t)

def parse (ts : Tokens) : Option Program := do
  let (k,n,name,t) ← metadata ts
  let (first,t) ← spread k false t
  let (second,t) ← spread k false t
  let (third,t) ← spread k false t
  let (last,t) ← spread k false t
  let (cursor,t) ← direct k t
  let (outbound,inbound,text,t) ← across k t
  let [] ← rejectedCalls k t | none
  pure ⟨k,n,name,[first,second,third,last],cursor,outbound,inbound,text⟩

end JsProof.Test262.SmTypedWalk
