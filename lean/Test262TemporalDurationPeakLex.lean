import Test262TemporalDurationPeakRun
import Test262TemporalDurationExcessLex

/-!
An integer grammar for property values and a dedicated token for the decimal just below 2^53. Template literals are checked against the entire supported interpolation.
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

abbrev Tokens := TemporalLex.Tokens

def decimal := "9007199254740991.999999999"

/-- Keep the decimal token distinct from integers, identifier names and
    BigInt literals. Only the assertion production can consume it. -/
def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | fuel+1,line,'`'::cs => do
    let (s,t) ← TemporalInfinity.template [] cs
    return ⟨.js (.word (mark s)),line⟩ :: (← scan fuel false t)
  | fuel+1,line,c::cs => do
    if digit c then
      if let some t := TemporalDurationExcess.dropFixed (bytes decimal) (c::cs) then
        guard (t.head?.all fun k => !idPart k && k != '.')
        return ⟨.js (.word "#decimal"),line⟩ :: (← scan fuel false t)
      let (n,t) ← TemporalDurationLimit.numeral (c.toNat-48) cs
      return ⟨.js (.number n),line⟩ :: (← scan fuel false t)
    let (p,t) ← Runtime.Lex.read false line c cs
    match p with
    | .space next => scan fuel next t
    | .symbol k => return ⟨.js k,line⟩ :: (← scan fuel false t)

def lexAll (s : String) : JsProof.Result Tokens :=
  match scan (s.utf8ByteSize + 1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported duration table token"

end JsProof.Test262.TemporalDurationPeak
