import ObjectTemporalLargeShiftStep
import Test262TemporalDisplayUnits
import Test262TemporalDefaultDuration
import Test262TemporalShiftErrorSyntax

/-!
Read the ordered pairs of ordinary duration-like records and diagnostic
strings. Accept a single template referring to the second destructured
binding. The operation is resolved from the arrow body.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalLargeShift
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalLex (take Reader word string arrow)
open TemporalInvalid (Realm Live Site Ready Caught)
open TemporalTypes (Bag Stored Available Clean duration validDuration negateDuration)
open TemporalStringPrecision (Bound bound Saved)
open GeneratorMeta (key ascii V)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)

abbrev Tokens := TemporalLex.Tokens

structure Row where
  fields : Bag
  label : Text
  deriving Lean.ToExpr

structure Program where
  receiver : Input
  rows : List Row
  sub : Bool
  deriving Lean.ToExpr

def Program.site (p : Program) := TemporalShiftError.site p.receiver.family p.sub

def diagnostics (cs : List Char) := TemporalDisplayTable.searchLabel cs 0
  ["${descr} put the result out of range`"]

def lexAll (s : String) : Result Tokens :=
  match TemporalInvalid.scanWith diagnostics (s.utf8ByteSize + 1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported calendar arithmetic token"

namespace Read

def rows : Nat → Reader (List Row)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let some t := take [.rb] ts then return ([],t)
    let (xs,t) ← TemporalTypes.Read.literal (← take [.lb] ts)
    let (s,t) ← string (← take [.comma] t)
    let (tail,t) ← rows n (← take [.rb,.comma] t)
    return (⟨xs,s⟩::tail,t)

def body (ts : Tokens) : Option Bool := do
  let t ← take [.semi,.word "for",.lp,.word "const",.lb,.word "arg",.comma,.word "descr",
    .rb,.word "of",.word "cases",.rp,.lc,.word "assert",.dot,.word "throws",.lp,
    .word "RangeError",.comma,.lp,.rp] ts
  let (op,t) ← word (← take [.word "instance",.dot] (← arrow t))
  guard (op = "add" ∨ op = "subtract")
  let [] ← take [.lp,.word "arg",.rp,.comma,.word (TemporalInvalid.tag 0),.rp,.semi,.rc] t | none
  return op == "subtract"

end Read

def parse (ts : Tokens) : Option Program := do
  let (input,t) ← TemporalConstruct.construct (← take [.word "const",.word "instance",.eq] ts)
  let (xs,t) ← Read.rows 13 (← take [.semi,.word "const",.word "cases",.eq,.lb] t)
  return ⟨input,xs,← Read.body t⟩

end JsProof.Test262.TemporalLargeShift
