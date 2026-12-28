import Test262EntryFailureRun

/-! Strictly delimited method bodies. Every user exception site must
construct the one fresh, locally declared empty error constructor.
Neither comments nor a trailing comma stand in for a missing field. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.EntryFailure
open DescriptorScripts.Parser (Reader Tokens)
open Assignments (ascii)

def closeObject : Tokens → Option Tokens
  | .comma :: .rc :: rest | .rc :: rest => some rest
  | _ => none

def textOrNull : Reader Input
  | .word "null" :: rest => some (.nullish,rest)
  | .text s :: rest => some (.text s,rest)
  | _ => none

def failTest : Tokens → Option Tokens
  | .word "throw" :: .word "new" :: .word "Test262Error" :: .lp :: .text _ ::
    .rp :: .semi :: .rc :: rest => some rest
  | _ => none

def raiseCustom (ctor : Option String) : Tokens → Option Tokens
  | .word "throw" :: .word "new" :: .word x :: .lp :: .rp :: .semi :: .rc :: ts => do
    guard (some x == ctor)
    return ts
  | _ => none

def guardedSet (id : String) : Tokens → Option Tokens
  | .word "if" :: .lp :: .word ref :: .rp :: .lc :: ts => do
    let .word assigned :: .gt :: .word "true" :: .semi :: rest ← failTest ts | none
    guard (id == ref && id == assigned)
    return rest
  | _ => none

def field (index : Nat) : Tokens → Option Tokens
  | .decimal n :: rest => do guard (index == n); return rest
  | .text s :: rest => do guard ((index == 0 && s == ascii "0") || (index == 1 && s == ascii "1")); return rest
  | _ => none

def pair (ctor : Option String) : Reader Entry
  | .word "get" :: keys => do
    let .lp :: .rp :: .lc :: body ← field 0 keys | none
    if let .word "return" :: .text v :: .semi :: .rc :: .comma :: .word "get" :: more := body then
      let .lp :: .rp :: .lc :: thrown ← field 1 more | none
      return (.secondThrows v,← closeObject (← raiseCustom ctor thrown))
    return (.firstThrows,← closeObject (← raiseCustom ctor body))
  | ts => do
    let .colon :: .lc :: .word "toString" :: .colon :: .word "function" ::
      .lp :: .rp :: .lc :: body ← field 0 ts | none
    let key ← closeObject (← raiseCustom ctor body)
    return (.convertThrows,← closeObject key)

def entryExpr (ctor : Option String) : Reader Entry
  | .lc :: rest => pair ctor rest
  | ts => do
    let (v,tail) ← textOrNull ts
    return (.primitive v,tail)

def resultExpr (ctor : Option String) : Reader Next
  | .lc :: .word "get" :: .word "done" :: .lp :: .rp :: .lc :: body => do
    return (.badDone,← closeObject (← raiseCustom ctor body))
  | .lc :: .word "done" :: .colon :: .word "false" :: .comma ::
    .word "get" :: .word "value" :: .lp :: .rp :: .lc :: body => do
    return (.badValue,← closeObject (← raiseCustom ctor body))
  | .lc :: .word "done" :: .colon :: .word "false" :: .comma ::
    .word "value" :: .colon :: xs => do
    let (e,tail) ← entryExpr ctor xs
    return (.pair e,← closeObject tail)
  | ts => do
    let (v,tail) ← textOrNull ts
    return (.primitive v,tail)

def readNext (ctor guardName : Option String) : Reader Next
  | .word "null" :: tail => do
    guard guardName.isNone
    return (.nullish,tail)
  | .word "function" :: .lp :: .rp :: .lc :: xs => do
    let body ← match guardName with
      | none => some xs
      | some x => guardedSet x xs
    if let .word "return" :: expression := body then
      let (next,.semi :: .rc :: rest) ← resultExpr ctor expression | none
      return (next,rest)
    return (.raises,← raiseCustom ctor body)
  | _ => none

def readClose (outer : Option String) : Reader Return
  | .word "function" :: .lp :: .rp :: .lc :: body => do
    if let some tail := failTest body then return (.raises,tail)
    let some x := outer | none
    let .rc :: rest ← guardedSet x body | none
    return (.mark,rest)
  | _ => none

end JsProof.Test262.EntryFailure
