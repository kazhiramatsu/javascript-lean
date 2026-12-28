import Test262IteratorPlanSyntax

/-!
Read only static, empty error subclasses or derived Iterator classes.
Preserve all explicit abrupt operations and the order of property reads.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorPlan
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open Iteration (Demand Record)

namespace Read

def errorName (x : String) : Bool :=
  ["Test262Error","Error","TypeError"].contains x || Realm.freshError x

def className (x : String) : Bool :=
  (decide ((bytes x).take 8 = bytes "Iterator") ||
      decide ((bytes x).reverse.take 8 = (bytes "Iterator").reverse)) && !(x == "Iterator") &&
    identifier x && !Realm.names.contains x

def localName : Reader String := fun t => do
  let (x,t) ← word t
  guard (Realm.available x && x != "returnCalls")
  return (x,t)

def error : Reader String := fun t => do
  let (x,t) ← word t
  guard (errorName x)
  return (x,t)

def thrown : Reader String := fun t => do
  let (x,t) ← error (← take [.word "throw",.word "new"] t)
  return (x,← take [.lp,.rp,.semi] t)

def readBool : Reader Bool
  | ⟨.word "true",_,_⟩::t => some (true,t)
  | ⟨.word "false",_,_⟩::t => some (false,t)
  | _ => none

def endObject (t : Tokens) : Option Tokens :=
  take [.comma,.rc] t <|> take [.rc] t

def result : Reader Body := fun t => do
  if let some (v,t) := datum t then return (.primitive v,t)
  let t ← take [.lc] t
  if let some t := take [.word "get",.word "done",.lp,.rp,.lc] t then
    let (x,t) ← thrown t
    let (v,t) ← datum (← take [.rc,.comma,.word "value",.colon] t)
    return (.doneGetter x v,← endObject t)
  let (d,t) ← readBool (← take [.word "done",.colon] t)
  let (x,t) ← thrown (← take [.comma,.word "get",.word "value",.lp,.rp,.lc] t)
  return (.valueGetter d x,← endObject (← take [.rc] t))

def next : Reader Body := fun t => do
  if let some t := take [.word "get",.word "next",.lp,.rp,.lc] t then
    let (x,t) ← thrown t
    return (.getter x,← take [.rc] t)
  let t ← take [.word "next",.lp,.rp,.lc] t
  if let some (x,t) := thrown t then return (.abrupt x,← take [.rc] t)
  let (v,t) ← result (← take [.word "return"] t)
  return (v,← take [.semi,.rc] t)

def close : Reader Closer := fun t => do
  let t ← take [.word "return",.lp,.rp,.lc] t
  if let some (x,t) := thrown t then return (.abrupt x,← take [.rc] t)
  return (.count,← take [.word "++",.word "returnCalls",.semi,.word "return",
    .lc,.rc,.semi,.rc] t)

def optional (parse : Reader α) (t : Tokens) : Option α × Tokens :=
  match parse t with
  | some (v,ts) => (some v,ts)
  | none => (none,t)

def declare : Reader Command := fun t => do
  let (x,t) ← word (← take [.word "class"] t)
  let (p,t) ← word (← take [.word "extends"] t)
  let t ← take [.lc] t
  if p == "Error" then
    guard (Realm.freshError x)
    return (.error x,← take [.rc] t)
  guard (className x && !errorName x && (p == "Iterator" || className p))
  let (n,t) := optional next t
  let (r,t) := optional close t
  guard (n.isSome || r.isSome)
  return (.classDef ⟨x,p,n,r⟩,← take [.rc] t)

end Read
end JsProof.Test262.IteratorPlan
