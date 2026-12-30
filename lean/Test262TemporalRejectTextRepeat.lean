import Test262TemporalRejectTextRead

/-!
Parse the exact repeat count rather than materializing the string
during source elaboration. Preserve unit order and the explicit
Number assertion in the concatenation case.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRejectText
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Site Fixture Row Attempt Live Ready Caught Shared Loaded)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalLex (Reader take word arrow family string)
open TemporalInvalid (Invoked Setup Built text)
open TemporalRejectStrings (Bound beginCall)
open RejectText (duration long repeated numeral)

def repeatBinding (name digit : String) (ts : Tokens) : Option (Nat × Tokens) := do
  let t ← take [.word "var",.word name,.eq,.str (ascii digit),.dot,.word "repeat",.lp] ts
  let ⟨.js (.number (n+1)),_⟩::t := t | none
  return (n,← take [.rp,.semi] t)

def numberString (ts : Tokens) : Option Program := do
  let (n,t) ← repeatBinding "ones" "1" ts
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "Number",.lp,.word "ones",.rp,
    .comma,.word "Infinity",.rp,.semi,.word "var",.word "time",.eq] t
  let (v,t) ← TemporalConstruct.construct t
  guard (v.family = .time)
  let t ← take [.semi,.word "var",.word "str",.eq,.str (ascii "PT"),.plus,.word "ones",
    .plus,.str (ascii "S"),.semi] t
  let (op,t) ← word (← take [.word "time",.dot] (← beginCall t))
  guard (op = "add" ∨ op = "subtract")
  let [] ← take [.lp,.word "str",.rp,.rp,.semi] t | none
  let method := if op = "add" then TemporalInvalid.Op.add else .subtract
  return ⟨⟨.time,method⟩,some ⟨"time",v⟩,.statements [⟨.digits true 1 n 83,.receiver⟩]⟩

def columns : List (Bool × Char) :=
  [(false,'Y'),(false,'M'),(false,'W'),(false,'D'),(true,'H'),(true,'M'),(true,'S')]

def templateCalls (n : Nat) : List (Bool × Char) → Tokens → Option (List Entry)
  | [],[] => some []
  | [],_::_ => none
  | (clock,u)::xs,ts => do
    let label := (if clock then "PT" else "P") ++ "${inf}" ++ String.singleton u
    let t ← take [.word "Temporal",.dot,.word "Duration",.dot,.word "from",.lp,
      .word (TemporalInfinity.mark label),.rp,.rp,.semi] (← beginCall ts)
    return ⟨.digits clock 9 n u.toNat,.direct⟩ :: (← templateCalls n xs t)

def templates (ts : Tokens) : Option Program := do
  let (n,t) ← repeatBinding "inf" "9" ts
  return ⟨factory,none,.statements (← templateCalls n columns t)⟩

def parse (ts : Tokens) : Option Program :=
  direct ts <|> comparisons ts <|> member ts <|> iteration ts <|> numberString ts <|> templates ts

end JsProof.Test262.TemporalRejectText
