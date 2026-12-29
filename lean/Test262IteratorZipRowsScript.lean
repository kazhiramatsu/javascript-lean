import Test262IteratorZipRowsLoops

/-!
Select the consumer syntactically. Always consume the final token.
The bare creation form accepts only transcript checks, so a reference
to a missing result variable cannot be silently accepted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZipRows
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden)
open IteratorZip (symbol cursorNext helperProto requestFn findId root routine)
open IteratorDraft (ctor arrayProto valuesId arrayIterProto)
open Iteration
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey)
open Assign (lengthKey indexKey)


namespace Read
open IteratorZip.Read (same compare endCheck endObj decl initLog body push closePush nonLine
  natural bool staticMethod)
open KeyedTable.Read (Reader take label word text Atom)
open IteratorStream.Read (list commaList)

def declarations (sc : Scope) : Reader (Option Input) := fun t => do
  if let some u := decl "iterables" t then
    let (src,u) ← input sc true true u
    return (some src,← take [.semi] u)
  return (none,t)

def logCheck : Reader Check := fun t => do
  let (trace,t) ← list text (← take [.word "log",.comma] (← compare t))
  return (.trace trace,← endCheck t)

def iterated (sc : Scope) (src : Input) (t : Tokens) : Option Program := do
  if let some t := result t then
    let cs ← membership 12 t
    guard (!cs.isEmpty)
    return ⟨src,.next 1 true,cs⟩
  let t ← requested "third" (← requested "second" (← requested "first" t))
  let cs ← checks (check sc true) 24 t
  guard (!cs.isEmpty)
  return ⟨src,.next 3 false,cs⟩

def parse (t : Tokens) : Option Program := do
  let header := plainHeader t
  let (sc,t) ← scope (header.getD t)
  let (bound,t) ← declarations sc t
  if let some u := decl "it" t then
    let (src,u) ← invocation sc bound u
    let u ← take [.semi] u
    if header.isSome then plain src u
    else if let some _ := take [.word "for"] u then
      guard bound.isSome
      matrix src u
    else iterated sc src u
  else
    guard header.isNone
    if let some u := decl "result" t then
      let u ← take [.word "Array",.dot,.word "from",.lp] u
      let (src,u) ← invocation sc bound u
      let cs ← checks (check sc false) 24 (← take [.rp,.semi] u)
      guard (!cs.isEmpty)
      return ⟨src,.collect,cs⟩
    guard sc.logged
    let (src,t) ← invocation sc bound t
    let (trace,[]) ← logCheck (← take [.semi] t) | none
    return ⟨src,.create,[trace]⟩

end Read

abbrev parse := Read.parse
end JsProof.Test262.IteratorZipRows
