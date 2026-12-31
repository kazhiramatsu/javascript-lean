import Test262TemporalZonePrototypeRun
import Test262TemporalInfinityLex

/-!
Parse the descriptor loop and the accessor functions, including the
restricted line breaks after return and the exact template substitutions.
Both comparison operands are independent constructor expressions.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZonePrototype
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Site Live Ready)
open TemporalPartialAccess (replace Outside)
open TemporalInvalid.Example (ctor box)
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved)
open TemporalText (Fresh Returned)
open Rounding (Civil)
open TemporalPrecision (Pristine Bag Seen)
open TemporalInvalid (MemberLookup Enters New)
open TemporalFast (enabled content)

open TemporalLex (take word)
open TemporalConstruct (construct)
open TemporalInfinity (mark)
abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalInfinity.lexAll

def strings : List String → Tokens → Option Tokens
  | [],ts => take [.rb] ts
  | a::as,ts => do
    let t ← take [.str (ascii a)] ts
    let t ← if as.isEmpty then some t else take [.comma] t
    strings as t

def log (what : String) (ts : Tokens) : Option Tokens :=
  take [.word "actual",.dot,.word "push",.lp,.word (mark (what ++ " ${property}")),.rp,.semi] ts

def body (ts : Tokens) : Option Tokens := do
  let t ← log "get" ts
  let t ← take [.word "const",.word "value",.eq,.word "prototypeDescrs",.lb,.word "property",
    .rb,.dot,.word "get",.dot,.word "call",.lp,.word "this",.rp,.semi,.word "return"] t
  let ⟨.js .lc,false⟩::t := t | none
  let t ← log "toString" (← take [.word "toString",.lp,.rp,.lc] t)
  let ⟨.js (.word "return"),_⟩::⟨.js (.word "value"),false⟩::t := t | none
  let t ← take [.dot,.word "toString",.lp,.rp,.semi,.rc,.comma,.word "valueOf",.lp,.rp,.lc] t
  let t ← log "valueOf" t
  let ⟨.js (.word "return"),_⟩::⟨.js (.word "value"),false⟩::t := t | none
  take [.semi,.rc,.comma,.rc,.semi,.rc,.comma,.rc,.rp,.semi,.rc] t

def loop (ts : Tokens) : Option Tokens := do
  let t ← take [.word "const",.word "actual",.eq,.lb,.rb,.semi,
    .word "const",.word "prototypeDescrs",.eq,.word "Object",.dot,.word "getOwnPropertyDescriptors",
    .lp,.word "Temporal",.dot,.word "ZonedDateTime",.dot,.word "prototype",.rp,.semi,
    .word "const",.word "getters",.eq,.lb] ts
  let t ← strings names t
  body (← take [.semi,.word "for",.lp,.word "const",.word "property",.word "of",.word "getters",
    .rp,.lc,.word "Object",.dot,.word "defineProperty",.lp,.word "Temporal",.dot,
    .word "ZonedDateTime",.dot,.word "prototype",.comma,.word "property",.comma,.lc,
    .word "get",.lp,.rp,.lc] t)

def member : String → Option TemporalInvalid.Op
  | "equals" => some .equals
  | "since" => some .since
  | "until" => some .until
  | "round" => some .round
  | _ => none

def calls (ts : Tokens) : Option (TemporalInvalid.Op × List Task × Tokens) := do
  if let some t := take [.word "const",.word "instance",.eq] ts then
    let (x,t) ← construct t
    let (m,t) ← word (← take [.semi,.word "instance",.dot] t)
    let op ← member m
    let t ← if op = .round then
      take [.lp,.lc,.word "relativeTo",.colon,.word "arg",.comma,
        .word "largestUnit",.colon,.str (ascii "years"),.rc,.rp,.semi] t
    else take [.lp,.word "arg",.rp,.semi] t
    return (op,[.member x],t)
  let t ← take [.word "Temporal",.dot,.word "PlainDate",.dot] ts
  if let some t := take [.word "from",.lp,.word "arg",.rp,.semi] t then
    return (.fromString,[.fromValue],t)
  let (x,t) ← construct (← take [.word "compare",.lp,.word "arg",.comma] t)
  let (y,t) ← construct (← take [.rp,.semi,.word "Temporal",.dot,.word "PlainDate",.dot,
    .word "compare",.lp] t)
  return (.compare,[.compare true x,.compare false y],← take [.comma,.word "arg",.rp,.semi] t)

def parse (ts : Tokens) : Option Program := do
  let t ← loop ts
  let (x,t) ← construct (← take [.word "const",.word "arg",.eq] t)
  let (op,qs,t) ← calls (← take [.semi] t)
  let [] ← take [.word "assert",.dot,.word "compareArray",.lp,.word "actual",
    .comma,.lb,.rb,.rp,.semi] t | none
  return ⟨x,op,qs⟩

end JsProof.Test262.TemporalZonePrototype
