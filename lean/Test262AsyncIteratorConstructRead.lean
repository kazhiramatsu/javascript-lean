import Test262AsyncIteratorConstructSyntax

/-!
Named results and the reset of the local constructor-call array
are read in program order. Unknown bindings, unreported outputs and
extra script text cannot match the grammar.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorConstruct
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take text word datum Reader)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)
open IteratorCells (State Memory)
open IteratorCells.Id (root source iterProto arrayProto stringProto arrayIter stringIter)
open IteratorCells (plain)
open Assignment.Closing (returnKey)
open AsyncIteratorReject (Parts)
open AsyncIteratorReject.Assertion (Constructor Case allocate waitOn)
open AsyncFromSync (Payload)
open AsyncIteratorReject.Assertion (attach establish)
open AsyncIteratorCopy (Item request asyncKey Cell Entries Route)

namespace Read
open AsyncIteratorCopy.Read (rhs number)
open AsyncIteratorReject.Read (enter complete)
open IteratorCopy.Read (endAssertion)

def assertEq : Parts := [.word "assert",.dot,.word "sameValue",.lp]
def assertArray : Parts := [.word "assert",.dot,.word "compareArray",.lp]

def equalsN (t : Tokens) : Option (Nat × Tokens) := do
  let (n,t) ← number (← take [.comma] t)
  return (n,← endAssertion t)

def equalsList (t : Tokens) : Option (List Nat × Tokens) := do
  let (ns,t) ← array (← take [.comma] t)
  return (ns,← endAssertion t)

def isArray (name : String) := take [.word "assert",.lp,.word "Array",.dot,
  .word "isArray",.lp,.word name,.rp]

def report (b : Builder) : Reader Claim := fun t => do
  if let some t := isArray "result" t then return (.isArray,← endAssertion t)
  if let some t := take (assertArray ++ [.word "result"]) t then
    let (ns,t) ← equalsList t
    return (.actual ns,t)
  if let some t := take (assertEq ++ [.word "result"]) t then
    if let some t := take [.dot,.word "length"] t then
      let (n,t) ← equalsN t
      return (.length n,t)
    let (i,t) ← number (← take [.lb] t)
    let (v,t) ← equalsN (← take [.rb] t)
    return (.item i v,t)
  let .records := b | none
  if let some t := take [.word "assert",.lp,.word "result",.word "instanceof",.word "MyArray"] t then
    return (.belongs,← endAssertion t)
  if let some t := take (assertEq ++ [.word "constructorCalls",.dot,.word "length"]) t then
    let (n,t) ← equalsN t
    return (.calls n,t)
  let (i,t) ← number (← take (assertArray ++ [.word "constructorCalls",.lb]) t)
  let (xs,t) ← equalsList (← take [.rb] t)
  return (.arguments i xs,t)

def reports (b : Builder) : Nat → Reader (List Claim)
  | 0,_ => none
  | n+1,t => do
    let some (x,t) := report b t | return ([],t)
    let (xs,t) ← reports b n t
    return (x::xs,t)

def trial (b : Builder) : Reader Trial := fun t => do
  let t ← take [.word "result",.eq,.word "await"] t
  let (x,t) ← call b t
  let (cs,t) ← reports b 10 (← take [.semi] t)
  guard (!cs.isEmpty)
  let clear := take [.word "constructorCalls",.dot,.word "splice",.lp,.decimal 0,.rp,.semi] t
  if clear.isSome then
    let .records := b | none
  return (⟨x,cs,clear.isSome⟩,clear.getD t)

def trials (b : Builder) : Nat → Reader (List Trial)
  | 0,_ => none
  | n+1,t => do
    if (take [.rc] t).isSome then return ([],t)
    let (x,t) ← trial b t
    let (xs,t) ← trials b n t
    return (x::xs,t)

def custom (t : Tokens) : Option Program := do
  let (b,t) ← constructor t
  if let some t := take [.word "let"] t then
    let (xs,t) ← trials b 4 t
    guard (!xs.isEmpty)
    complete t
    return ⟨b,.fulfilled xs⟩
  let (xs,t) ← failures b 4 t
  guard (!xs.isEmpty)
  complete t
  return ⟨b,.rejected xs⟩

def intrinsic (t : Tokens) : Option Program := do
  let (xs,t) ← array (← take (rhs "promise" ++ method ++ [.lp]) t)
  let t ← take ([.rp,.semi] ++ rhs "array" ++ [.word "await",.word "promise",.semi]) t
  complete (← endAssertion (← isArray "array" t))
  return ⟨.intrinsic,.fulfilled [⟨.array xs,[.isArray],false⟩]⟩

def boolean : Reader Bool
  | ⟨.word "false",_,_⟩::t => some (false,t)
  | ⟨.word "true",_,_⟩::t => some (true,t)
  | _ => none

def resolve : Parts := [.word "Promise",.dot,.word "resolve",.lp]

def exhausting (t : Tokens) : Option Program := do
  let t ← take ([.word "let",.word "returnCalled",.eq,.word "false",.semi] ++
    rhs "iterator" ++ [.lc,.word "i",.colon,.decimal 0,.comma,.word "next",.lp,.rp,.lc,
      .word "return"]) t
  let start := take resolve t
  let a := start.isSome
  let (n,t) ← number (← take [.word "this",.dot,.word "i",.word "<"] (start.getD t))
  guard (n ≤ 8)
  let ⟨.word "++",_,false⟩::t ← take [.word "?",.lc,.word "value",.colon,.word "this",
    .dot,.word "i"] t | none
  let t ← take [.comma,.word "done",.colon,.word "false",.rc,.colon,.lc,.word "value",.colon,
    .word "undefined",.comma,.word "done",.colon,.word "true",.rc] t
  let endArgs : Parts := if a then [.rp] else []
  let symbol := if a then "asyncIterator" else "iterator"
  let t ← take (endArgs ++ [.semi,.rc,.comma,.word "return",.lp,.rp,.lc,.word "returnCalled",
    .eq,.word "true",.semi,.word "return"] ++ (if a then resolve else []) ++
    [.lc,.word "done",.colon,.word "true",.rc] ++ endArgs ++ [.semi,.rc,.comma,.lb,
    .word "Symbol",.dot,.word symbol,.rb,.lp,.rp,.lc,.word "return",.word "this",.semi,
    .rc,.rc,.semi]) t
  let t ← take (rhs "result" ++ [.word "await"] ++ method ++ [.lp,.word "iterator",.rp,.semi])
    (← enter t)
  let (xs,t) ← equalsList (← take (assertArray ++ [.word "result"]) t)
  let (flag,t) ← boolean (← take (assertEq ++ [.word "returnCalled",.comma]) t)
  complete (← endAssertion t)
  return ⟨.intrinsic,.fulfilled [⟨.custom a n,[.actual xs,.returned flag],false⟩]⟩

end Read

def parse (t : Tokens) : Option Program := do
  if let some t := AsyncIteratorReject.Read.enter t then
    return ← Read.intrinsic t <|> Read.custom t
  Read.exhausting t
end JsProof.Test262.AsyncIteratorConstruct
