import Test262IteratorCopySyntax

/-!
A constructor can block creation, index definition or the final
length assignment. The two plain-source attempts share an inert
array-like input. No user function can mutate that input in this
fragment. Every reference to a local binding is checked.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorCopy
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take word text datum number Reader)
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)

namespace Read

def endObject (t : Tokens) : Option Tokens :=
  take [.comma,.rc] t <|> take [.rc] t

def locked (t : Tokens) : Option Tokens := do
  let t ← take [.word "this",.comma,.str (Assignments.ascii "0"),.comma,.lc,
    .word "writable",.colon,.word "true",.comma,.word "configurable",.colon,.word "false"]
    (← take define t)
  take [.rp,.semi] (← endObject t)

def sealed (t : Tokens) : Option Tokens :=
  take [.word "this",.dot,.word "length",.eq,.decimal 0,.semi,.word "Object",.dot,
    .word "preventExtensions",.lp,.word "this",.rp,.semi] t

def ctor (x : String) (param : Bool) : Reader Constructor := fun ts => do
  let t ← take [.word "var",.word x,.eq,.word "function",.lp] ts
  let t ← if param then take [.word "_length"] t else some t
  let t ← take [.rp,.lc] t
  let (c,t) ← (do
    if let some t := locked t then return (Constructor.locked,t)
    if let some t := sealed t then return (Constructor.sealed,t)
    if let some t := take thrown t then return (Constructor.throwing,t)
    guard (x = "poisonedPrototypeLength")
    return (Constructor.setter,t))
  return (c,← take [.rc,.semi] t)

def ctorName (x : String) : Bool :=
  x == "C" || x == "constructorSetsIndex0ConfigurableFalse" || x == "poisonedPrototypeLength"

def builder : Reader (Option String × Constructor) := fun ts => do
  if let some (x,_) := (take [.word "var"] ts).bind word then
    if ctorName x then
      let (c,t) ← ctor x false ts
      return ((some x,c),t)
  return ((none,.array),ts)

def setter (t : Tokens) : Option Tokens := do
  let t ← take [.word "poisonedPrototypeLength",.dot,.word "prototype",.comma,
    .str (Assignments.ascii "length"),.comma,.lc,.word "set",.colon,.word "function",.lp,
    .word "_",.rp,.lc] (← take define t)
  take [.rc,.rc,.rp,.semi] (← take thrown t)

def count : Reader Number := fun t => do
  let (n,t) ← number (← take [.word "var",.word "closeCount",.eq] t)
  return (n,← take [.semi] t)

def mapper (t : Tokens) : Option Tokens := do
  let t ← take [.word "var",.word "mapFn",.eq,.word "function",.lp,.rp,.lc] t
  take [.rc,.semi] (← take thrown t)

def checkCount (initial : Option Number) : Reader (Option Counter) := fun t => do
  let some start := initial | return (none,t)
  let (n,t) ← number (← take [.word "assert",.dot,.word "sameValue",.lp,
    .word "closeCount",.comma] t)
  return (some ⟨start,n⟩,← endAssertion t)

def scripted (ts : Tokens) : Option (List Attempt) := do
  let ((name,c),t) ← builder ts
  let (initial,t) := match count t with
    | some (n,t) => (some n,t)
    | none => (none,t)
  let (map,t) := match mapper t with
    | some t => (Mapper.throwing,t)
    | none => (Mapper.missing,t)
  let (x,t) ← word (← take [.word "var"] t)
  guard (x == "items" || x == "itemsPoisonedSymbolIterator" || x == "itemsPoisonedIteratorValue")
  let t ← take [.eq,.lc,.rc,.semi] t
  let t ← if c = .setter then setter t else some t
  let (m,t) ← method x initial.isSome t
  let (expect,t) ← assertion t
  let t ← take [.word x] (← fromStart name t)
  let t ← match map with
    | .throwing => take [.comma,.word "mapFn"] t
    | _ => some t
  let (counter,[]) ← checkCount initial (← closeCall t) | none
  return [⟨.iterable m,c,map,expect,counter⟩]

def plainOne (n : Nat) (x : String) : Reader Attempt := fun t => do
  let (c,t) ← ctor x true t
  let (expected,t) ← assertion t
  let t ← take [.word "items"] (← fromStart (some x) t)
  return (⟨.plain n,c,.missing,expected,none⟩,← closeCall t)

def plain (ts : Tokens) : Option (List Attempt) := do
  let t ← take [.word "var",.word "items",.eq,.lc,.word "length",.colon] ts
  let ⟨.decimal n,_,_⟩::t := t | none
  guard (n ≤ 16)
  let (a,t) ← plainOne n "A1" (← take [.semi] (← endObject t))
  if t.isEmpty then return [a]
  let (b,[]) ← plainOne n "A2" t | none
  return [a,b]

end Read

def parse (ts : Tokens) : Option Program := do
  let attempts ← Read.scripted ts <|> Read.plain ts <|> Read.series 16 ts
  guard (!attempts.isEmpty)
  return ⟨attempts⟩
end JsProof.Test262.IteratorCopy
