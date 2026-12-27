import Test262KeyedGroupPositive

/-!
Throwing records distinguish invalid arguments, failure of next,
callback exceptions and failures of key conversion. A test's expected
constructor is checked against the actual terminal exception.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedGroup
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Keyed.Groups (Mode)

namespace Read
open KeyedTable.Read (Reader take word datum items text label endStmt)

def startError : Reader Expected := fun t => do
  let (x,t) ← word (← take [.word "assert",.dot,.word "throws",.lp] t)
  let t ← take [.comma,.word "function",.lp,.rp,.lc] t
  match x with
  | "TypeError" => return (.typeError,t)
  | "Test262Error" => return (.testError,t)
  | _ => none

def finishError (t : Tokens) : Option Tokens := do
  let t ← close (← take [.rp] t)
  take [.semi] (← label t)

def failed (m : Mode) (src : Source) (cb : Body) (e : Expected) : Exercise :=
  { mode := m, source := src, callback := cb, expected := some e }

def invalidCallback : Reader Exercise := fun t => do
  let (e,t) ← startError t
  let (m,t) ← mode t
  let (src,t) ← literal none t
  let t ← take [.comma] t
  if let some t := take [.lc,.rc] t then return (failed m src .blank e,← finishError t)
  let (d,t) ← datum t
  return (failed m src (.primitive d) e,← finishError t)

def invalidInput : Reader Exercise := fun t => do
  let (e,t) ← startError t
  let (m,t) ← mode t
  let (d,t) ← datum (← take [.word "makeIterable",.lp,.lc,.rc,.comma] t)
  let t ← take [.rp,.comma,.word "throws"] t
  return (failed m (.missing d) .fail e,← finishError t)

def invalids (read : Reader Exercise) (t : Tokens) : Option Program := do
  let errors ← many read 16 t
  guard (!errors.isEmpty)
  return ⟨errors⟩

def invalid (t : Tokens) : Option Program := do
  let t ← thrown (← take [.word "const",.word "throws",.eq,.word "function",.lp,.rp,.lc] t)
  let t ← take [.semi,.word "function",.word "makeIterable",.lp,.word "obj",.comma,
    .word "iteratorFn",.rp,.lc,.word "obj",.lb,.word "Symbol",.dot,.word "iterator",.rb,
    .eq,.word "iteratorFn",.semi,.word "return",.word "obj",.semi,.rc] t
  invalids invalidInput t

def failing (t : Tokens) : Option Program := do
  let (e,t) ← startError t
  let (some (name,src),t) ← declared none t | none
  let (m,t) ← mode t
  let (cb,t) ← callback none (some name) false (← take [.word name,.comma] t)
  let [] ← finishError t | none
  return ⟨[failed m src cb e]⟩

def next (t : Tokens) : Option Program := do
  let t ← take [.word "const",.word "throwingIterator",.eq,.lc,
    .lb,.word "Symbol",.dot,.word "iterator",.rb,.colon,.word "function",.lp,.rp,.lc,
    .word "return",.word "this",.semi,.rc,.comma,.word "next",.colon,.word "function",
    .word "next",.lp,.rp,.lc] t
  let (e,t) ← startError (← take [.rc,.semi] (← thrown t))
  let (m,t) ← mode t
  let (cb,t) ← callback none none false (← take [.word "throwingIterator",.comma] t)
  let [] ← finishError t | none
  return ⟨[failed m .nextThrows cb e]⟩

def closeTest (t : Tokens) : Option Program := do
  let (d,t) ← datum (← take [.word "var",.word "returnCalls",.eq,.decimal 0,.semi,
    .word "var",.word "iterable",.eq,.lc,.rc,.semi,.word "iterable",.lb,.word "Symbol",
    .dot,.word "iterator",.rb,.eq,.word "function",.lp,.rp,.lc,.word "return",.lc,
    .word "next",.colon,.word "function",.lp,.rp,.lc,.word "return",.lc,.word "value",.colon] t)
  let t ← count "returnCalls" (← take [.comma,.word "done",.colon,.word "false",.rc,.semi,
    .rc,.comma,.word "return",.colon,.word "function",.lp,.rp,.lc] t)
  let (e,t) ← startError (← take [.word "return",.lc,.rc,.semi,.rc,.rc,.semi,.rc,.semi] t)
  let (m,t) ← mode t
  let (cb,t) ← callback none none false (← take [.word "iterable",.comma] t)
  let t ← check (← finishError t)
  let (v,[]) ← result (← take [.word "returnCalls"] t) | none
  return ⟨[{(failed m (.endless d) cb e) with checks := [.closes v]}]⟩
end Read

def parse (t : Tokens) : Option Program :=
  Read.positive t <|> Read.invalid t <|> Read.invalids Read.invalidCallback t <|>
    Read.failing t <|> Read.next t <|> Read.closeTest t
end JsProof.Test262.KeyedGroup
