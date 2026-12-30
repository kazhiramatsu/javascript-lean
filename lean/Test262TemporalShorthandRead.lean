import Test262TemporalShorthandExecute

/-!
Read both loops and the exact getter body. A line terminator after
throw, an omitted finally block, a nonconfigurable getter and a
different deletion target all fail before the proof is attempted.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalShorthand
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalRound (Point Held Created)
open TemporalInvalid (Realm Live Site MemberLookup Enters)
open TemporalPrecision (Pristine Bag Seen)
open TemporalOptions (fieldKey)
open TemporalStringPrecision (Bound bound)
open TemporalLex (Reader take word string arrow)
open Objects.Temporal.Options (Measure Group Field)
open Resolution (singular plural names guard_true)
open TemporalInvalid (Op)
open TemporalRoundUnits (Added)

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalInfinity.lexAll

def shape (q : Shape) : Reader Shape := fun ts => do
  let xs := q.props.map (fun f => Runtime.Lexeme.str (ascii f.name))
  let t ← take (xs.intersperse .comma) ts
  return (q,← take [.rb,.semi] t)

def loopHead : List Runtime.Lexeme :=
  [.word "for",.lp,.word "const",.word "prop",.word "of",.word "props",.rp,.lc]

def attach (ts : Tokens) : Option Tokens := do
  let t ← take [.word "Object",.dot,.word "defineProperty",.lp,.word "Object",.dot,
    .word "prototype",.comma,.word "prop",.comma,.lc,.word "get",.lp,.rp,.lc,
    .word "throw"] (← take loopHead ts)
  let ⟨.js (.word "new"),false⟩ :: t := t | none
  take [.word "Test262Error",.lp,
    .word (TemporalInfinity.mark "Object.prototype.${prop} was looked up"),.rp,.semi,.rc,
    .comma,.word "configurable",.colon,.word "true",.comma,.rc,.rp,.semi,.rc] t

def parse (ts : Tokens) : Option Program := do
  let t ← take [.word "const",.word "props",.eq,.lb] ts
  let (q,t) ← shape .point t <|> shape .duration t <|> shape .total t
  let t ← take [.word "try",.lc,.word "const",.word "instance",.eq] (← attach t)
  let (x,t) ← TemporalConstruct.construct t
  let t ← take [.semi,.word "instance",.dot,.word q.op.name,.lp,.str hour,.rp,.semi,.rc,
    .word "finally",.lc] t
  let [] ← take [.word "delete",.word "Object",.dot,.word "prototype",.lb,.word "prop",
    .rb,.semi,.rc,.rc] (← take loopHead t) | none
  return ⟨q,x⟩

end JsProof.Test262.TemporalShorthand
