import Test262IteratorMutateSyntax

/-!
The shifted value expression is evaluated by the iterator's val
getter. That accessor exists even when next throws immediately. The
normal path evaluates value before done and constructs Object without
arguments.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorMutate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take word text datum number Reader)
open Assignment.Closing (Hooks)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)

open IteratorCopy.Read (endAssertion)
open IteratorCells (Elements PropertiesList Observation Memory State)
open IteratorCells.Read (binding value declaration Atoms pairs)
open IteratorBuild.Read (small equal expected)
open IteratorMap.Read (copy)

namespace Read

def updated (t : Tokens) : Option Program := do
  let (xs,t) ← declaration "array" t
  let t ← take (beginCall false ++ [.word "if",.lp,.word "index",.plus,.decimal 1,.word "<"]
    ++ length "array" ++ [.rp,.lc,.word "array",.lb,.word "index",.plus,.decimal 1,.rb,.eq]) t
  let (x,t) ← value t
  let (y,t) ← expected [.word "value"] (← take [.semi,.rc] t)
  let t ← equal [.word "index"] (ordinal false) t
  let t ← equal (length "a") (length "array") (← take ([.word "return",.word "value",.semi,.rc]
    ++ invoke "array" false true) t)
  let (z,[]) ← loop (length "a") t | none
  return .updated xs x y z

def checks : Nat → Reader (List Observation)
  | 0,_ => none
  | n+1,t => do
    let some t := take (IteratorBuild.Read.same ++ [.word "a",.lb]) t | return ([],t)
    let (i,t) ← small t
    let (v,t) ← value (← take [.rb,.comma] t)
    let (xs,t) ← checks n (← endAssertion t)
    return ((i,v)::xs,t)

def identity (t : Tokens) : Option Program := do
  let (xs,t) ← declaration "array" t
  let t ← inside "array" true (← take (beginCall true) t)
  let t ← equal (length "a") (length "array") (← take ([.word "return",.word "value",.semi,.rc]
    ++ invoke "array" true true) t)
  let (observed,[]) ← checks 12 t | none
  return .identity xs observed

def counter (ts : Tokens) : Option Program := do
  let (xs,t) ← declaration "array" ts
  let t ← take (binding "obj" ++ [.lc,.lb,.word "Symbol",.dot,.word "iterator",.rb,.lp,.rp,.lc,
    .word "return",.lc,.word "index",.colon,.decimal 0,.comma,.word "next",.lp,.rp,.lc]) t
  let (failNext,t) ← (do
    if let some t := take IteratorCopy.Read.thrown t then return (true,t)
    let t ← take [.word "return",.lc,.word "value",.colon,.word "this",.dot,.word "val",
      .comma,.word "done",.colon,.word "this",.dot,.word "isDone",.rc,.semi] t
    return (false,t))
  let (n,t) ← small (← take [.rc,.comma,.word "isDone",.colon,.word "false",.comma,
    .word "get",.word "val",.lp,.rp,.lc,.word "this",.dot,.word "index",.word "++",.semi,
    .word "if",.lp,.word "this",.dot,.word "index",.word ">"] t)
  guard (decide (n ≤ 9))
  let (base,t) ← small (← take [.rp,.lc,.word "this",.dot,.word "isDone",.eq,.word "true",
    .semi,.rc,.word "return"] t)
  let t ← take [.word "<<",.word "this",.dot,.word "index",.semi,.rc,.rc,.semi,.rc,.rc,.semi] t
  if failNext then
    let (.testError,t) ← IteratorCopy.Read.assertion t | none
    let [] ← IteratorCopy.Read.closeCall (← take [.lp,.word "obj"] t) | none
    return .counter xs n base true
  let t ← take (binding "a" ++ IteratorBuild.Read.fromCall "Object" ++ [.word "obj",.rp,.semi]) t
  let t ← equal [.word "typeof",.word "a"] [.word "typeof",.lc,.rc] t
  let [] ← IteratorCells.Read.loop "a" "array" t | none
  return .counter xs n base false

end Read

def parse (ts : Tokens) : Option Program :=
  Read.added ts <|> Read.deleted ts <|> Read.updated ts <|> Read.identity ts <|> Read.counter ts
end JsProof.Test262.IteratorMutate
