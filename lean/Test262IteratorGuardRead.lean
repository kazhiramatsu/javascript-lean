import Test262IteratorGuardArguments

/-!
Source bindings are disjoint by grammar. The closable receiver has
a literal prototype link and a getter which must never run during
validation failure. An array helper is required exactly for compareArray.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorGuard
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method Callback)
open Iteration.Guard (Edition Need)

namespace Read
open IteratorPlan.Read (readBool endObject)

def genBody : Reader (Option Datum) := fun t => do
  let t ← take [.lp,.rp,.lc] t
  if let some u := take [.rc] t then return (none,u)
  let t ← take [.word "yield"] t
  let tok::_ := t | none
  guard (!tok.line)
  let (v,t) ← datum t
  return (some v,← take [.semi,.rc] t)

def gen : Reader Cmd := fun t => do
  if let some t := take [.word "function",.word "*"] t then
    let (x,t) ← generatorName t
    let (v,t) ← genBody t
    return (.generator x v,t)
  let (x,t) ← iteratorName (← take [.word "let"] t)
  guard (x != "closable")
  let t ← take [.eq] t
  if let some t := take [.lp,.word "function",.word "*"] t then
    let (v,t) ← genBody t
    return (.instance x v,← take [.rp,.lp,.rp,.semi] t)
  let (g,t) ← generatorName t
  return (.create x g,← take [.lp,.rp,.semi] t)

def closable : Reader Cmd := fun t => do
  let t ← take [.word "let",.word "closable",.eq,.lc,.word "__proto__",.colon,
    .word "Iterator",.dot,.word "prototype",.comma,.word "get",.word "next",.lp,.rp,.lc,
    .word "throw",.word "new",.word "Test262Error",.lp] t
  let (_,t) ← text t
  let t ← take [.rp,.semi,.rc,.comma,.word "return",.lp,.rp,.lc,.word "closed",
    .eq,.word "true",.semi,.word "return",.lc,.rc,.semi,.rc] t
  return (.closable,← take [.semi] (← endObject t))

def poison : Reader Cmd := fun t => do
  let t ← take [.word "Object",.dot,.word "defineProperty",.lp,.word "Number",.dot,
      .word "prototype",.comma,.str (GeneratorMeta.ascii "next"),.comma,.lc,.word "get",
      .colon,.word "function",.lp,.rp,.lc,.word "throw",.word "new",.word "Test262Error",
      .lp,.rp,.semi,.rc] t
  return (.poison,← take [.rp,.semi] (← endObject t))

def statements : Reader Cmd := fun t => do
  if let some t := take [.word "let",.word "nonCallable",.eq,.lc,.rc,.semi] t then
    return (.object,t)
  if let some t := take [.word "class",.word "ShouldNotGetValueOf",.lc,.rc] t then
    return (.customError,t)
  let declaration := take [.word "let"] t
  let t := declaration.getD t
  if let some t := take [.word "closed",.eq] t then
    let (v,t) ← readBool t
    return (.closed declaration.isSome v,← take [.semi] t)
  return (.effects declaration.isSome,← take [.word "effects",.eq,.lb,.rb,.semi] t)

def texts : Nat → Reader (List Text)
  | 0 => fun _ => none
  | n+1 => fun t => do
    if let some u := take [.rb] t then return ([],u)
    let (x,t) ← text t
    if let some u := take [.rb] t then return ([x],u)
    let (tail,t) ← texts n (← take [.comma] t)
    return (x::tail,t)

def assertions : Reader Cmd := fun t => do
  let t ← take [.word "assert",.dot] t
  if let some t := take [.word "sameValue",.lp,.word "closed",.comma] t then
    let (v,t) ← readBool t
    return (.same v,← take [.rp,.semi] t)
  let (xs,t) ← texts 8 (← take [.word "compareArray",.lp,.word "effects",.comma,.lb] t)
  return (.compare xs,← take [.rp,.semi] t)

def command (t : Tokens) :=
  gen t <|> statements t <|> closable t <|> poison t <|> assertions t <|> check t

def commands : Nat → Tokens → Option (List Cmd)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (cmd,t) ← command t
    return cmd :: (← commands n t)

end Read

def parse (ts : Tokens) : Option Program := do
  let body ← Read.commands 32 ts
  guard (body.any (fun cmd => match cmd with | .check .. => true | _ => false))
  return ⟨body⟩
end JsProof.Test262.IteratorGuard
