import Test262TemporalTimeRetryRun
import Test262TemporalOptionalRead

/-!
The retry must repeat the call, down to the binding and constructor
arguments. The only intervening mutation writes a safe integer minute.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalTimeRetry
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Site Realm Live Fixture Attempt Operand Op)
open TemporalTypes (Part Bag Made Stored Access Clean Global TypeErrorInfo)
open TemporalText (Bound Expect Returned)
open GeneratorMeta (V key ascii)
open TemporalLeap (Entered Copies)

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalInvalid.lexAll

namespace Read
open TemporalLex (Reader take arrow endTest)

def args : TemporalInvalid.Op → Reader Attempt
  | .compare => fun ts => do
    let (x,t) ← TemporalConstruct.construct (← take [.lp,.word "props",.comma] ts)
    return (.compare true (.fresh x),← take [.rp] t)
  | .toZonedDateTime => fun ts => do
    let t ← take [.lp,.lc,.word "plainTime",.colon,.word "props",.comma,.word "timeZone",
      .colon,.str (ascii "UTC"),.rc,.rp] ts
    return (.plainTimeBag,t)
  | op => fun ts => do
    return (if op == .fromString then .direct else .receiver,← take [.lp,.word "props",.rp] ts)

def call (b : Option Fixture) (ts : Tokens) : Option (Site × Attempt × Tokens) := do
  let (s,t) ← TemporalOptional.Read.target b ts
  let (a,t) ← args s.op t
  return (s,a,t)

def sameLiteral : Literal → Literal → Bool
  | .integer x,.integer y => decide (x = y)
  | .big x,.big y => decide (x = y)
  | .text x,.text y => decide (x = y)
  | .missing,.missing => true
  | _,_ => false

def same : Attempt → Attempt → Bool
  | .compare true (.fresh x),.compare true (.fresh y) =>
    decide (x.family = y.family) && x.args.isEqv y.args sameLiteral
  | .direct,.direct | .receiver,.receiver | .plainTimeBag,.plainTimeBag => true
  | _,_ => false
end Read

open TemporalLex (take arrow endTest)
def parse (ts : Tokens) : Option Program := do
  let (false,b,t) ← TemporalOptional.Read.inputs ts | none
  let t ← take [.word "const",.word "props",.eq,.lc,.rc,.semi,
    .word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,.lp,.rp] t
  let (s,a,t) ← Read.call b (← arrow t)
  let t ← take [.word "props",.dot,.word "minute",.eq] (← endTest t)
  let (.integer n,t) ← TemporalConstruct.literal t | none
  guard (Literal.safe (.integer n))
  let (u,c,t) ← Read.call b (← take [.semi,.word "const",.word "result",.eq] t)
  guard (s.family = u.family ∧ s.op = u.op ∧ Read.same a c = true)
  let (x,[]) ← TemporalLeap.Parser.expect "result" (← take [.semi] t) | none
  return ⟨s,b,a,n,x⟩

end JsProof.Test262.TemporalTimeRetry
