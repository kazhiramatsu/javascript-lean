import Test262TemporalInfinityLex

/-!
Use the same receiver, method, argument position, spelling of the
computed field, and option bindings for each corresponding pair of
calls. Only either the primitive or its own observer can supply the
numeric argument.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.TemporalInfinity
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Fixture Live Ready)
open TemporalTypes (Part Bag Clean)
open GeneratorMeta (V key ascii)
open Values (Text Number)

open TemporalLex (Reader word take arrow family string)

namespace Parser

def op : String → Option TemporalInvalid.Op
  | "from" => some .fromString
  | "compare" => some .compare
  | "equals" => some .equals
  | "since" => some .since
  | "until" => some .until
  | "with" => some .withFields
  | "toPlainDate" => some .toPlainDate
  | _ => none

def start (b : Option Fixture) (ts : Tokens) : Option (Site × Tokens) := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "RangeError",.comma,.lp,.rp] ts
  let t ← arrow t
  if let some (f,t) := family t then
    let (name,t) ← word (← take [.dot] t)
    let m ← op name
    guard (!m.proto)
    if m = .compare then
      let some x := b | none
      guard (x.name = "other" ∧ x.input.family = f)
    else guard b.isNone
    return (⟨f,m⟩,← take [.lp] t)
  let some x := b | none
  guard (x.name = "instance")
  let (name,t) ← word (← take [.word "instance",.dot] t)
  let m ← op name
  guard m.proto
  return (⟨x.input.family,m⟩,← take [.lp] t)

def field (p : Program) : Option String := do
  if p.computed then return "${prop}"
  let [k] := p.keys | none
  return k.name

def object (p : Program) (value : String) (ts : Tokens) : Option Tokens := do
  let t ← take [.lc] ts
  let t ← if p.spread then take [.word "#spread",.word "base",.comma] t
    else if p.gregorian then take [.word "era",.colon,.str (ascii "ad"),.comma] t else some t
  let t ← if p.computed then take [.lb,.word "prop",.rb] t else take [.word (← field p)] t
  take [.colon,.word value,.rc] t

def description (p : Program) : Option String := do
  let stem := (← field p) ++ " property cannot be ${inf}"
  return mark (if p.options then stem ++ " (overflow ${overflow}" else stem)

def call (p : Program) (second : Bool) (observer : Option String) (ts : Tokens) : Option Tokens := do
  let (s,t) ← start p.binding ts
  guard (TemporalTypes.Read.same p.site s)
  let cmp := decide (s.op = .compare)
  guard (!second || cmp)
  let t ← if second then take [.word "other",.comma] t else some t
  let t ← object p (observer.getD "inf") t
  let t ← if cmp && !second then take [.comma,.word "other"] t else some t
  let t ← if p.options then take [.comma,.lc,.word "overflow",.rc] t else some t
  let t ← take [.rp] t
  let t ← if observer.isNone then take [.comma,.word (← description p)] t else some t
  take [.rp,.semi] t

def logEntry (p : Program) (kind : String) (ts : Tokens) : Option Tokens := do
  let label := kind ++ " " ++ (← field p) ++ ".valueOf"
  if p.computed then take [.word (mark label)] ts else take [.str (ascii label)] ts

def monitored (p : Program) (second : Bool) (id : String) (ts : Tokens) : Option Tokens := do
  let calls := "calls" ++ id
  let obj := "obj" ++ id
  let t ← take [.word "const",.word calls,.eq,.lb,.rb,.semi,
    .word "const",.word obj,.eq,.word "TemporalHelpers",.dot,.word "toPrimitiveObserver",.lp,
    .word calls,.comma,.word "inf",.comma] ts
  let t ← if p.computed then take [.word "prop"] t else take [.str (ascii (← field p))] t
  let t ← call p second (some obj) (← take [.rp,.semi] t)
  let t ← take [.word "assert",.dot,.word "compareArray",.lp,.word calls,.comma,.lb] t
  let t ← logEntry p "get" t
  let t ← logEntry p "call" (← take [.comma] t)
  take [.rb,.comma,.str (ascii "it fails after fetching the primitive value"),.rp,.semi] t

end Parser

end JsProof.Test262.TemporalInfinity
