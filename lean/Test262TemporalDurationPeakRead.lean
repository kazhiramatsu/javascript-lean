import Test262TemporalDurationPeakLex

/-!
Read both loops including declarations, signs, destructuring, argument order and the optional replacement of the three calendar fields.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationPeak
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalLex (take word string Reader)
open TemporalInfinity (mark)
open TemporalDurationLimit (Row)

namespace Read

def rows : Nat → List Row → Reader (List Row)
  | 0,_,_ => none
  | fuel+1,rev,ts => do
    if let some t := take [.rb,.semi] ts then return (rev.reverse,t)
    let (arg,t) ← TemporalDurationLimit.Read.source (← take [.lb] ts)
    let (desc,t) ← string (← take [.comma] t)
    rows fuel (⟨arg,desc⟩::rev) (← take [.rb,.comma] t)

def beginAssert := take [.word "assert",.dot,.word "sameValue",.lp]

def finish (suffix : String) :=
  take [.comma,.word (mark ("operation succeeds with ${descr}" ++ suffix)),.rp,.semi]

def empty := take [.word "new",.word "Temporal",.dot,.word "Duration",.lp,.rp]

def signed (neg : Bool) (ts : Tokens) := if neg then take [.minus] ts else some ts

def pair (first neg : Bool) (ts : Tokens) : Option Tokens := do
  let name := if first then "result1" else "result2"
  let t ← take [.word "const",.word name,.eq,.word "Temporal",.dot,.word "Duration",
    .dot,.word "compare",.lp] ts
  let t ← if first then empty (← take [.word "arg",.comma] t)
          else take [.comma,.word "arg"] (← empty t)
  let t ← beginAssert (← take [.rp,.semi] t)
  let t ← signed (if first then neg else !neg) (← take [.word name,.comma] t)
  finish (if first then " (first argument)" else " (second argument)") (← take [.number 1] t)

def operation : Reader Mode := fun ts => do
  if let some t := take [.word "Temporal",.dot,.word "Duration",.dot,.word "from"] ts then
    return (.factory,t)
  let (op,t) ← word (← take [.word "instance",.dot] ts)
  match op with
  | "add" => return (.plus,t)
  | "subtract" => return (.minus,t)
  | _ => none

def observation (neg : Bool) : Reader Mode := fun ts => do
  if let some t := pair true neg ts then return (.compare,← pair false neg t)
  let (m,t) ← operation (← take [.word "const",.word "result",.eq] ts)
  let t ← beginAssert (← take [.lp,.word "arg",.rp,.semi] t)
  let t ← take [.word "result",.dot] t
  let t ← if m.edit then
      take [.word "with",.lp,.lc,.word "years",.colon,.number 0,.comma,.word "months",
        .colon,.number 0,.comma,.word "weeks",.colon,.number 0,.rc,.rp,.dot] t
    else some t
  let (unit,t) ← string (← take [.word "total",.lp] t)
  guard (unit = GeneratorMeta.ascii "seconds")
  let t ← signed (m.sign neg) (← take [.rp,.comma] t)
  return (m,← finish "" (← take [.word "#decimal"] t))

def block (neg : Bool) : Reader (List Row × Mode) := fun ts => do
  let name := if neg then "minCases" else "maxCases"
  let (ys,t) ← rows 17 [] (← take [.word "const",.word name,.eq,.lb] ts)
  let t ← take [.word "for",.lp,.word "const",.lb,.word "arg",.comma,
    .word "descr",.rb,.word "of",.word name,.rp,.lc] t
  let (m,t) ← observation neg t
  return ((ys,m),← take [.rc] t)

def instanceDecl (ts : Tokens) : Option Tokens := do
  let t ← empty (← take [.word "const",.word "instance",.eq] ts)
  take [.semi] t

end Read

def parse (ts : Tokens) : Option Program := do
  let start := Read.instanceDecl ts
  let ((hi,m),t) ← Read.block false (start.getD ts)
  let ((lo,n),[]) ← Read.block true t | none
  guard (m = n ∧ start.isSome = m.math)
  return ⟨m,hi,lo⟩

end JsProof.Test262.TemporalDurationPeak
