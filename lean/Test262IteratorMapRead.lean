import Test262IteratorMapSyntax

/-!
Read the transfer and return statements that implement a live
next-result cursor. Its first two items, completion object and
mapper return aliases are separate bindings. A second Array.from
invocation on the same input receives another iterator.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorMap
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take word text datum number Reader)
open Assignment.Closing (Hooks)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)

namespace Read

def result (x : String) (d : Bool) : List KeyedTable.Read.Atom :=
  [.word "var",.word x,.eq,.lc,.word "done",.colon,.word (if d then "true" else "false"),
    .comma,.word "value",.colon,.lc,.rc,.rc,.semi]

def aliasName (x y : String) : List KeyedTable.Read.Atom :=
  [.word "var",.word x,.eq,.word y,.semi]

def assign (x y : String) : List KeyedTable.Read.Atom := [.word x,.eq,.word y,.semi]

def items := blank "items"

def method (current more : String) : List KeyedTable.Read.Atom :=
  [.word "items",.lb,.word "Symbol",.dot,.word "iterator",.rb,.eq,.word "function",.lp,
    .rp,.lc,.word "return",.lc,.word "next",.colon,.word "function",.lp,.rp,.lc] ++
    aliasName "result" current ++ assign current more

def endMethod : List KeyedTable.Read.Atom :=
  [.word "return",.word "result",.semi,.rc,.rc,.semi,.rc,.semi]

def two := method "nextResult" "nextNextResult" ++
  [.word "nextNextResult",.eq,.lc,.word "done",.colon,.word "true",.rc,.semi] ++ endMethod

def mapper : List KeyedTable.Read.Atom := [.word "var",.word "mapFn",.eq,.word "function",.lp]

def signature := mapper ++ [.word "value",.comma,.word "idx",.rp,.lc]

def invoke := copy ++ [.word "items",.comma,.word "mapFn"]

def args (ts : Tokens) : Option Program := do
  let t ← take (empty "args") ts
  let t ← take (result "secondResult" false) (← take (result "firstResult" false) t)
  let t ← take [.word "args",.dot,.word "push",.lp,.word "arguments",.rp,.semi,.rc,.semi]
    (← take signature t)
  let t ← take (aliasName "nextResult" "firstResult") (← take items t)
  let t ← take (aliasName "nextNextResult" "secondResult") t
  tail .args (← take (two ++ invoke ++ done) t)

def returns (t : Tokens) : Option Program := do
  let t ← take (blank "secondReturnVal") (← take (blank "firstReturnVal") t)
  let t ← take (signature ++ aliasName "returnVal" "nextReturnVal" ++
    assign "nextReturnVal" "nextNextReturnVal" ++ assign "nextNextReturnVal" "null" ++
    [.word "return",.word "returnVal",.semi,.rc,.semi]) t
  let t ← take (aliasName "nextReturnVal" "firstReturnVal" ++
    aliasName "nextNextReturnVal" "secondReturnVal") t
  let t ← take (items ++ [.word "var",.word "result",.semi]) t
  tail .values (← take (two ++ store ++ invoke ++ done) t)

def receiver (t : Tokens) : Option Program := do
  let t ← take (mapper ++ [.rp,.lc,.word "thisVals",.dot,.word "push",.lp,.word "this",
    .rp,.semi,.rc,.semi] ++ items) t
  let (kind,t) := match take (blank "thisVal") t with
    | some t => (Receiver.explicit,t)
    | none =>
      match take [.word "var",.word "global",.eq,.word "function",.lp,.rp,.lc,
        .word "return",.word "this",.semi,.rc,.lp,.rp,.semi] t with
      | some t => (.global,t)
      | none => (.implicit,t)
  let t ← take (two ++ invoke) t
  let t ← if kind = .explicit then take [.comma,.word "thisVal"] t else some t
  tail (.receiver kind) (← take done t)

def mapped (ts : Tokens) : Option Program := do
  let t ← take (empty "thisVals" ++ result "nextResult" false ++
    result "nextNextResult" false) ts
  returns t <|> receiver t

def copyItems := store ++ copy ++ [.word "items"] ++ done

def direct (ts : Tokens) : Option Program := do
  let t ← take (items ++ result "firstIterResult" false ++ result "secondIterResult" false ++
    result "thirdIterResult" true) ts
  let t ← take (aliasName "nextIterResult" "firstIterResult" ++
    aliasName "nextNextIterResult" "secondIterResult" ++ [.word "var",.word "result",.semi]) t
  let t ← take (method "nextIterResult" "nextNextIterResult" ++
    assign "nextNextIterResult" "thirdIterResult" ++ endMethod) t
  tail .pair (← take copyItems t)

def lengths (ts : Tokens) : Option Program := do
  let t ← take (items ++ [.word "var",.word "result",.comma,.word "nextIterResult",.comma,
    .word "lastIterResult",.semi]) ts
  let t ← take (method "nextIterResult" "lastIterResult" ++ endMethod) t
  let t ← take [.word "nextIterResult",.eq,.word "lastIterResult",.eq,.lc,.word "done",
    .colon,.word "true",.rc,.semi] t
  let (first,t) ← observations (← take copyItems t)
  let t ← take [.word "nextIterResult",.eq,.lc,.word "done",.colon,.word "false",.rc,.semi,
    .word "lastIterResult",.eq,.lc,.word "done",.colon,.word "true",.rc,.semi] t
  let (last,[]) ← observations (← take copyItems t) | none
  return ⟨.lengths,first,some last⟩

end Read

def parse (ts : Tokens) : Option Program :=
  Read.list ts <|> Read.args ts <|> Read.mapped ts <|> Read.direct ts <|> Read.lengths ts
end JsProof.Test262.IteratorMap
