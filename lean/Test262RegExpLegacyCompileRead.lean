import Test262RegExpLegacyCompileRun
import Test262StringLiteralScan

/-! A closed pair of construction schedules. The reader separately
retains which realm supplied each asserted TypeError constructor. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpLegacyCompile
open Objects
open Values (Text Number)
open Objects.RegExpLegacyAccess
open RegExpLegacyRealm
open Objects.RegExpRecompile (reset reset_write positiveZero Finished)
open Objects.RegExpExec (lastKey)
open PrimitiveHome (key)

abbrev Tokens := List Lex.Kind
abbrev lexAll := StringLiteralScan.lexAll

def error : Tokens → Option (ErrorClass × Tokens)
  | .word "TypeError" :: t => some (.home,t)
  | .word "RangeError" :: t => some (.range,t)
  | .word "other" :: .dot :: .word "TypeError" :: t => some (.away,t)
  | _ => none

def begin : Tokens → Option (ErrorClass × Tokens)
  | .word "assert" :: .dot :: .word "throws" :: .lp :: t => do
    let (e,.comma :: .word "function" :: .lp :: .rp :: .lc :: inner) ← error t | none
    return (e,inner)
  | _ => none

def finish : Tokens → Option Tokens
  | .rc :: .comma :: .text _ :: .rp :: .semi :: t
  | .rc :: .rp :: .semi :: t => some t
  | _ => none

def method (arg : String) : Tokens → Option Tokens
  | .word "RegExp" :: .dot :: .word "prototype" :: .dot :: .word "compile" ::
    .dot :: .word "call" :: .lp :: .word actual :: .rp :: .semi :: t => do
    guard (arg = actual)
    finish t
  | _ => none

def result : Tokens → Option Bool
  | .word "assert" :: .dot :: .word comparison :: .lp :: .word "otherRealm_regexp" ::
    .dot :: .word "compile" :: .lp :: .rp :: .comma :: .word "otherRealm_regexp" :: t => do
    guard (comparison = "sameValue" ∨ comparison = "notSameValue")
    match t with
    | [.rp,.semi] | [.comma,.text _,.rp,.semi] => return comparison == "sameValue"
    | _ => none
  | _ => none

def dual (ts : Tokens) : Option Program := do
  let (x,first) ← begin ts
  let (y,.word "other" :: .dot :: second) ← begin (← method "otherRealm_regexp" first) | none
  return ⟨.foreign,x,y,← result (← method "regexp" second)⟩

def subclassBody (ts : Tokens) : Option Program := do
  let (x,.word "subclass_regexp" :: .dot :: .word "compile" :: .lp :: .rp ::
    .semi :: first) ← begin ts | none
  let (y,second) ← begin (← finish first)
  guard (x ≠ .away ∧ y ≠ .away)
  let [] ← method "subclass_regexp" second | none
  return ⟨.derived,x,y,true⟩

def secondInstance : Tokens → Option Program
  | .word "const" :: .word "otherRealm_regexp" :: .gt :: .word "new" :: .word "other" ::
    .dot :: .word "RegExp" :: .lp :: .text [] :: .rp :: .semi :: t => dual t
  | _ => none

def read : Tokens → Option Program
  | .word "const" :: .word "other" :: .gt :: .word "$262" :: .dot :: .word "createRealm" ::
    .lp :: .rp :: .dot :: .word "global" :: .semi :: .word "const" :: .word "regexp" ::
    .gt :: .word "new" :: .word "RegExp" :: .lp :: .text [] :: .rp :: .semi :: t =>
      secondInstance t
  | .word "const" :: .word "subclass_regexp" :: .gt :: .word "new" :: .lp ::
    .word "class" :: .word "extends" :: .word "RegExp" :: .lc :: .rc :: .rp ::
    .lp :: .text [] :: .rp :: .semi :: t => subclassBody t
  | _ => none

def parse (ts : Lex.Tokens) := read (ts.map (·.kind))

end JsProof.Test262.RegExpLegacyCompile
