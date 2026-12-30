import Test262TemporalOptionalProgram
import Test262TemporalTypesRead

/-!
The two calls must use the same operation, receiver and declared bag
bindings. A shorthand timeZone reference requires the earlier UTC
declaration. The final assertion consumes the rest of the source.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOptional
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Fixture Site Realm Live Ready)
open TemporalTypes (Bag Part Stored Clean Made Access)
open GeneratorMeta (key V ascii)
open TemporalText (Bound Fresh)
open TemporalRecord (other)

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalInvalid.lexAll

namespace Read
open TemporalLex (Reader take word family endTest)

def inputs (ts : Tokens) : Option (Bool × Option Fixture × Tokens) := do
  let utc := (take [.word "const",.word "timeZone"] ts).isSome
  if utc || (take [.word "const",.word "instance"] ts).isSome then
    let (some x,t) ← TemporalLeap.Parser.binding ts | none
    guard (x.name = "instance")
    return (utc,some x,t)
  return (false,none,ts)

def value (utc : Bool) (k : Part) (ts : Tokens) : Option (TemporalTypes.Atom × Tokens) := do
  if let some t := take [.colon] ts then return ← TemporalTypes.Read.fieldValue t
  guard (utc && k == .timeZone)
  return (.text (ascii "UTC"),ts)

def entries (utc : Bool) (xs : Bag) : Nat → Reader Bag
  | 0 => fun _ => none
  | n+1 => fun ts => do
    let (name,t) ← word ts
    let k ← TemporalTypes.part name
    let (a,t) ← value utc k t
    let more := (k,a) :: xs
    if let some t := take [.rc,.semi] t then return (more,t)
    let t ← take [.comma] t
    if let some t := take [.rc,.semi] t then return (more,t)
    entries utc more n t

def bag (utc : Bool) : Reader (String × Bag) := fun ts => do
  let (name,t) ← word (← take [.word "const"] ts)
  let (xs,t) ← entries utc [] 16 (← take [.eq,.lc] t)
  return ((name,xs),t)

def member : String → Option TemporalInvalid.Op
  | "equals" => some .equals
  | "since" => some .since
  | "until" => some .until
  | "add" => some .add
  | "subtract" => some .subtract
  | "toPlainDateTime" => some .toPlainDateTime
  | "toZonedDateTime" => some .toZonedDateTime
  | "withPlainTime" => some .withPlainTime
  | _ => none

def target (b : Option Fixture) : Reader Site := fun ts => do
  if let some x := b then
    let (name,t) ← word (← take [.word "instance",.dot] ts)
    return (⟨x.input.family,← member name⟩,t)
  let (f,t) ← family ts
  if let some t := take [.dot,.word "from"] t then return (⟨f,.fromString⟩,t)
  return (⟨f,.compare⟩,← take [.dot,.word "compare"] t)

def args (op : TemporalInvalid.Op) (id : String) (ts : Tokens) : Option Tokens :=
  match op with
  | .compare => take [.lp,.word id,.comma,.word id,.rp,.semi] ts
  | .toZonedDateTime =>
    take [.lp,.lc,.word "plainTime",.colon,.word id,.comma,.word "timeZone",.colon,
      .str (ascii "UTC"),.rc,.rp,.semi] ts
  | _ => take [.lp,.word id,.rp,.semi] ts

def assignment (b : Option Fixture) (name arg : String) : Reader Site := fun ts => do
  let (s,t) ← target b (← take [.word "const",.word name,.eq] ts)
  return (s,← args s.op arg t)

def observe : Reader Assertion := fun ts => do
  if let some t := take [.word "assert",.lp,.word "resultWithout",.dot,.word "equals",
      .lp,.word "resultWith",.rp] ts then
    return (.equals,← endTest t)
  if let some t := take [.word "assert",.dot,.word "sameValue",.lp,.word "resultWithout",
      .comma,.word "resultWith"] ts then
    return (.primitive,← endTest t)
  let t ← take [.word "TemporalHelpers",.dot,.word "assertDurationsEqual",.lp,
    .word "resultWithout",.comma,.word "resultWith"] ts
  return (.duration,← endTest t)
end Read

def parse (ts : Tokens) : Option Program := do
  let (utc,b,t) ← Read.inputs ts
  let ((name,xs),t) ← Read.bag utc t
  guard (name = "minimumProperties" ∨ name = "oneProperty")
  let (("allProperties",ys),t) ← Read.bag utc t | none
  let (s,t) ← Read.assignment b "resultWithout" name t
  let (q,t) ← Read.assignment b "resultWith" "allProperties" t
  guard (s.family = q.family ∧ s.op = q.op)
  let (a,[]) ← Read.observe t | none
  return ⟨b,s,xs,ys,a⟩

end JsProof.Test262.TemporalOptional
