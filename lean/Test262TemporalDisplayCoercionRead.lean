import Test262TemporalStringOption
import Test262TemporalFractionalDigits
import Test262Assert

/-!
Recognize six non-number inputs followed by the helper observer.
The Number 2 takes a separate numeric path in the specification. It
cannot be substituted for BigInt 2n in the throwing cases.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDisplayCoercion
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.CoerceOption (Sample Plan negatives fault)
open Objects.Temporal.Options (Field ascii)
open TemporalStringOption (Clear Walk Entry Bound Setup)
open TemporalRound (Point Converted)
open TemporalInvalid (Realm Site)
open TemporalTypes (Global TypeErrorInfo)
open TemporalLex (take word string arrow Reader)

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalInvalid.lexAll

def samples : List Sample := [.null,.yes,.no,.symbol,.big,.plain]

theorem nonnumeric (s : Sample) (mem : s ∈ samples) :
    s ∈ negatives ∧ s ≠ .number := by
  cases s <;> first | decide | contradiction

theorem errors : samples.map (fun s => TemporalStringOption.exception (fault s)) =
    [.range,.range,.range,.type,.range,.range] := rfl

structure Program where
  name : String
  input : Input
  reply : Text
  result : Text
  deriving Lean.ToExpr

def Program.source (p : Program) : TemporalStringOption.Program :=
  ⟨p.input,.display p.result,⟨.fractionalSecondDigits,none⟩,p.reply⟩

def invoke (name : String) (s : Sample) (ts : Tokens) := do
  let t ← take [.word name,.dot,.word "toString",.lp,.lc,.word "fractionalSecondDigits",.colon] ts
  take [.rc,.rp] (← TemporalStringOption.Inline.literal s t)

def steps (name : String) : List Sample → Tokens → Option Tokens
  | [],ts => some ts
  | s::ss,ts => do
    let t ← invoke name s (← TemporalStringOption.Inline.raises s ts)
    let (_,t) ← string (← take [.comma] t)
    steps name ss (← take [.rp,.semi] t)

def parse (ts : Tokens) : Option Program := do
  let (a,t) ← TemporalOptions.Read.binding ts
  let t ← steps a.name samples t
  let t ← take [.word "const",.word "expected",.eq,.lb,
    .str (ascii "get fractionalSecondDigits.toString"),.comma,
    .str (ascii "call fractionalSecondDigits.toString"),.comma,.rb,.semi,
    .word "const",.word "actual",.eq,.lb,.rb,.semi,.word "const",.word "observer",.eq,
    .word "TemporalHelpers",.dot,.word "toPrimitiveObserver",.lp,.word "actual",.comma] t
  let (x,t) ← string t
  let t ← take [.comma,.str (ascii "fractionalSecondDigits"),.rp,.semi,
    .word "const",.word "result",.eq] t
  let t ← invoke a.name .observer t
  let (s,t) ← string (← take [.semi,.word "assert",.dot,.word "sameValue",.lp,
    .word "result",.comma] t)
  let (_,t) ← string (← take [.comma] t)
  let (_,t) ← string (← take [.rp,.semi,.word "assert",.dot,.word "compareArray",.lp,
    .word "actual",.comma,.word "expected",.comma] t)
  let [] ← take [.rp,.semi] t | none
  return ⟨a.name,a.input,x,s⟩

end JsProof.Test262.TemporalDisplayCoercion
