import Test262TemporalLunarPairRows
import Test262TemporalMonthExclusionModel

/-!
The lexer recognizes contiguous <= in addition to the shared
tokens for strict equality and postfix increment. It retains line
breaks and template source, including the nested padStart argument.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthExclusion
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Civil MonthBound
open TemporalMonthBound (Mode excluded LiteralObject OptionsObject)
open TemporalInvalid (Realm Site Live)
open TemporalLunarDelta (numeric)
open GeneratorMeta (ascii key)
open Objects.Intl
open TemporalLex (take arrow family string)
open TemporalMerge.Parser (unsigned)

abbrev Tokens := TemporalLex.Tokens

open TemporalInfinity (mark template)

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | fuel+1,line,'<'::'='::t => do
    return ⟨.js (.word "#le"),line⟩ :: (← scan fuel false t)
  | fuel+1,line,'`'::cs => do
    let (s,t) ← template [] cs
    return ⟨.js (.word (mark s)),line⟩ :: (← scan fuel false t)
  | fuel+1,line,c::cs => do
    let (p,t) ← Runtime.Lex.read false line c cs
    match p with
    | .space next => scan fuel next t
    | .symbol k => return ⟨.js k,line⟩ :: (← scan fuel false t)

def lexAll (s : String) : JsProof.Result Tokens :=
  match scan (s.utf8ByteSize + 1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported month-code loop token"

def tail (f : Family) (ts : Tokens) : Option Tokens := do
  let t ← if f = .yearMonth then some ts else take [.word "day",.colon,.number 1,.comma] ts
  let t ← if f = .dateTime ∨ f = .zonedDateTime then
    take [.word "hour",.colon,.number 12,.comma,.word "minute",.colon,.number 34,.comma] t
    else some t
  let t ← TemporalLunarPair.utc (f == .zonedDateTime) t
  take [.word "calendar",.rc,.rp,.semi,.rc] t

def literal (ts : Tokens) : Option ((Family × Request) × Tokens) := do
  let (f,t) ← family (← take [.lc] (← TemporalLunarPair.throwing ts))
  let (year,t) ← unsigned (← take [.dot,.word "from",.lp,.lc,.word "year",.colon] t)
  let (str,t) ← string (← take [.comma,.word "monthCode",.colon] t)
  let c ← TemporalMonthBound.decode str
  let msg := ascii (c.text ++ " should not be a valid month code")
  let t ← tail f (← take [.comma] t)
  return ((f,⟨some year,c,.implicit⟩),← take [.comma,.str msg,.rp,.semi] t)

end JsProof.Test262.TemporalMonthExclusion
