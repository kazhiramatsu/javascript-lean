import Test262IteratorTraceSyntax

/-!
Read default-derived iterator classes and optional generator bodies.
The only generator suspension points are explicit yields of primitive
constants. A line terminator between yield and the value defers the file.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorTrace
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method staticRead hidden iterProto)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assignment.Closing (Hooks returnKey)
open Iteration.Helper (Phase Request Op Cursor)

open IteratorPlan (Binding)
open Iteration (Record)

namespace Read
open IteratorPlan.Read (thrown endObject optional readBool className)

def localName : Reader String := fun t => do
  let (x,t) ← word t
  guard (Realm.available x && x != "g")
  return (x,t)

def upperClass : Reader String := fun t => do
  let (x,t) ← word t
  guard (className x && (bytes x).head?.any (fun c => 'A' ≤ c && c ≤ 'Z'))
  return (x,t)

def error : Reader String := fun t => do
  let (x,t) ← thrown t
  guard (["Test262Error","Error","TypeError"].contains x)
  return (x,t)

def increment : Reader String := fun t => do
  let (x,t) ← localName (← take [.word "++"] t)
  return (x,← take [.semi] t)

def finish : Reader Exit := fun t => do
  if let some (x,t) := error t then return (.raise x,t)
  let t ← take [.word "return",.lc] t
  if let some t := take [.rc,.semi] t then return (.empty,t)
  let (d,t) ← readBool (← take [.word "done",.colon] t)
  let (v,t) ← datum (← take [.comma,.word "value",.colon] t)
  return (.step d v,← take [.semi] (← endObject t))

def action : Reader Action := fun t => do
  let (x,t) := optional increment t
  let (endAt,t) ← finish t
  return (⟨x,endAt⟩,← take [.rc] t)

def member (name : String) : Reader Member := fun t => do
  if let some t := take [.word "get",.word name,.lp,.rp,.lc] t then
    if let some u := take [.word "let",.word "n",.eq,.word "g",.lp,.rp,.semi,
        .word "return",.word "function",.lp,.rp,.lc,.word "return",.word "n",.dot,
        .word "next",.lp,.rp,.semi,.rc,.semi,.rc] t then
      guard (name == "next")
      return (.generator,u)
    let (a,t) ← action t
    return (.getter a,t)
  let (a,t) ← action (← take [.word name,.lp,.rp,.lc] t)
  return (.method a,t)

def declare : Reader Command := fun t => do
  let (x,t) ← upperClass (← take [.word "class"] t)
  let (n,t) ← member "next" (← take [.word "extends",.word "Iterator",.lc] t)
  let (r,t) := optional (member "return") t
  return (.define ⟨x,n,r⟩,← take [.rc] t)

def yields : Nat → Reader (List Datum)
  | 0 => fun _ => none
  | n+1 => fun t => do
    if let some t := take [.rc] t then return ([],t)
    let t ← take [.word "yield"] t
    let tok::_ := t | none
    guard (!tok.line)
    let (v,t) ← datum t
    let (vs,t) ← yields n (← take [.semi] t)
    return (v::vs,t)

def generator : Reader Command := fun t => do
  let (xs,t) ← yields 10 (← take [.word "function",.word "*",.word "g",.lp,.rp,.lc] t)
  return (.generator xs,t)

end Read
end JsProof.Test262.IteratorTrace
