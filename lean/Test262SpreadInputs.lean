import Test262SpreadSyntax

/-! Closed iterator method and argument syntax. Every admitted custom
iterator creates a fresh record on each use. A finite counter must reach
its stop value using exact, safe integer additions. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 8000

namespace JsProof.Test262.SpreadScripts.Parser
open Values Assignments.Parser

private def numbers : Reader (List Nat)
  | .decimal n :: .comma :: more => do
    let (tail,rest) ← numbers more
    return (n :: tail,rest)
  | .decimal n :: .rb :: rest => some ([n],rest)
  | _ => none

private def literal : Reader (List Nat)
  | .lb :: .rb :: xs => some ([],xs)
  | .lb :: xs => numbers xs
  | _ => none

private def raised : Tokens → Option Tokens
  | .word "throw" :: .word "new" :: .word "Test262Error" :: .lp :: .rp :: .semi ::
    .rc :: xs => some xs
  | _ => none

private def getter : Reader Custom
  | .word "return" :: .word "null" :: .semi :: .rc :: xs => some (.getterNull,xs)
  | xs => do return (.getterThrows,← raised xs)

-- Return the outer method's closing brace to the caller.
private def next : Reader Custom
  | .word "get" :: .word "next" :: .lp :: .rp :: .lc :: xs => do
    let .rc :: .semi :: rest ← raised xs | none
    return (.captureThrows,rest)
  | .word "next" :: .colon :: .word "function" :: .lp :: .rp :: .lc :: xs => do
    let (mode,.rc :: .semi :: rest) ← (match xs with
      | .word "return" :: .word "null" :: .semi :: .rc :: tail => some (Custom.advanceNull,tail)
      | .word "return" :: .lc :: .word "get" :: .word "done" :: .lp :: .rp ::
          .lc :: body => do
        let .rc :: .semi :: .rc :: tail ← raised body | none
        return (.doneThrows,tail)
      | body => do return (.advanceThrows,← raised body)) | none
    return (mode,rest)
  | _ => none

private def counted : Reader Custom
  | .decimal start :: .semi :: .word "return" :: .lc :: .word "next" :: .colon ::
    .word "function" :: .lp :: .rp :: .lc :: .word "nextCount" :: .sign false :: .gt ::
    .decimal 1 :: .semi :: .word "return" :: .lc :: .word "done" :: .colon ::
    .word "nextCount" :: .gt :: .gt :: .gt :: .decimal stop :: .comma ::
    .word "value" :: .colon :: .word "nextCount" :: .rc :: .semi :: .rc :: .rc ::
    .semi :: xs => do
      guard (start < stop ∧ stop - start ≤ 1024)
      return (.counted start stop,xs)
  | _ => none

private def method : Reader Custom
  | .word "return" :: .word "null" :: .semi :: xs => some (.callNull,xs)
  | .word "var" :: .word "nextCount" :: .gt :: xs => counted xs
  | .word "return" :: .lc :: xs => next xs
  | .word "throw" :: .word "new" :: .word "Test262Error" :: .lp :: .rp :: .semi :: xs =>
    some (.callThrows,xs)
  | _ => none

private def poisoned : Reader Custom
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .lc :: xs => do
    let (finished,fields) ← match xs with
      | .word "done" :: .colon :: .word "true" :: .rc :: tail => some (true,tail)
      | .rc :: tail => some (false,tail)
      | _ => none
    let .comma :: .text key :: .comma :: .lc :: .word "get" :: .colon ::
      .word "function" :: .lp :: .rp :: .lc :: body := fields | none
    guard (key = Assignments.ascii "value")
    let .rc :: .rp :: .semi :: .word "iter" :: .lb :: .word "Symbol" :: .dot ::
      .word "iterator" :: .rb :: .gt :: .word "function" :: .lp :: .rp :: .lc ::
      .word "return" :: .lc :: .word "next" :: .colon :: .word "function" ::
      .lp :: .rp :: .lc :: .word "return" :: .word "poisonedValue" :: .semi ::
      .rc :: .rc :: .semi :: .rc :: .semi :: rest ← raised body | none
    return (.valueThrows finished,rest)
  | _ => none

private def customize : Reader Custom
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word "iter" ::
    .comma :: .word "Symbol" :: .dot :: .word "iterator" :: .comma :: .lc ::
    .word "get" :: .colon :: .word "function" :: .lp :: .rp :: .lc :: xs => do
    let (mode,.rc :: .rp :: .semi :: rest) ← getter xs | none
    return (mode,rest)
  | .word "iter" :: .lb :: .word "Symbol" :: .dot :: .word "iterator" :: .rb ::
    .gt :: .word "function" :: .lp :: .rp :: .lc :: xs => do
    let (mode,.rc :: .semi :: rest) ← method xs | none
    return (mode,rest)
  | .word "var" :: .word "poisonedValue" :: .gt :: xs => poisoned xs
  | _ => none

def setup : Reader Setup
  | .word "var" :: .word "source" :: .gt :: xs => do
    let (items,.semi :: .word "var" :: .word "target" :: .semi :: rest) ← literal xs | none
    return (.source items,rest)
  | .word "var" :: .word "iter" :: .gt :: .lc :: .rc :: .semi :: xs => do
    let (mode,rest) ← customize xs
    return (.custom mode,rest)
  | xs => some (.plain,xs)

private def operand : Reader Operand
  | .word "function" :: .bang :: .lp :: .rp :: .lc :: body => do
    let .lp :: .rp :: rest ← raised body | none
    return (.generator,rest)
  | .word "unresolvableReference" :: rest => some (.missing,rest)
  | .word "iter" :: rest => some (.iter,rest)
  | .word "target" :: .gt :: .word "source" :: rest => some (.source true,rest)
  | .word "source" :: rest => some (.source false,rest)
  | xs => do
    let (items,rest) ← literal xs
    return (.literal items,rest)

private def slot : Reader Slot
  | .decimal n :: xs => some (.atom n,xs)
  | .dot :: .dot :: .dot :: xs => do
    let (op,rest) ← operand xs
    return (.spread op,rest)
  | .lc :: .dot :: .dot :: .dot :: .word "unresolvableReference" :: .rc :: xs =>
    some (.missingObject none,xs)
  | .lc :: .word "a" :: .colon :: .decimal n :: .comma :: .dot :: .dot :: .dot ::
    .word "unresolvableReference" :: .rc :: xs => some (.missingObject (some n),xs)
  | _ => none

def slots : Nat → Reader (List Slot)
  | 0, _ => none
  | n+1, xs => do
    let (s,rest) ← slot xs
    match rest with
    | .comma :: more =>
      let (tail,after) ← slots n more
      return (s :: tail,after)
    | _ => return ([s],rest)

end JsProof.Test262.SpreadScripts.Parser
