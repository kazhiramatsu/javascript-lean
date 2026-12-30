import Test262TemporalLunarPairModel

/-!
Read every literal, preserving the trailing commas. The numeric probe
for reject is a synchronous arrow with no line terminator before =>.
The default call and its assertion must follow outside that arrow.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalLunarPair
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Civil
open TemporalMerge (Params)
open TemporalLunarDelta (payload allowed bag dateFields numeric present allRead readAll)
open TemporalLunarUpdate (midnight)
open TemporalDistance (Host Live)
open GeneratorMeta (ascii)
open Objects.Intl
open TemporalLex (Reader take word arrow family)
open TemporalMerge.Parser (number unsigned monthCode helper)

def setup (id : String) (ts : Tokens) : Option (Civil.System × Tokens) := do
  let (name,t) ← TemporalLex.name (← take [.word "const",.word "calendar",.eq] ts)
  let s ← Civil.ofName name
  return (s,← take [.semi,.word "const",.word id,.eq,.lb] t)

def row (ts : Tokens) : Option (Row × Tokens) := do
  let (y,t) ← number (← take [.lc,.word "year",.colon] ts)
  let (m,t) ← unsigned (← take [.comma,.word "month",.colon] t)
  let (c,t) ← monthCode (← take [.comma,.word "monthCode",.colon] t)
  let (d,t) ← unsigned (← take [.comma,.word "day",.colon] t)
  let (r,t) ← number (← take [.comma,.word "referenceYear",.colon] t)
  if let some t := take [.rc,.comma] t then return (⟨y,m,c,d,r,none⟩,t)
  let (n,t) ← unsigned (← take [.comma,.word "referenceDay",.colon] t)
  return (⟨y,m,c,d,r,some n⟩,← take [.rc,.comma] t)

def rows : Nat → Reader (List Row)
  | 0 => fun _ => none
  | fuel+1 => fun t => do
    if let some (x,t) := row t then
      let (xs,t) ← rows fuel t
      return (x::xs,t)
    return ([],t)

def utc (zoned : Bool) (t : Tokens) : Option Tokens :=
  if zoned then take [.word "timeZone",.colon,.str (ascii "UTC"),.comma] t
  else some t

def invalid (f : Family) (t : Tokens) : Option (Nat × Tokens) := do
  let (n,t) ← unsigned (← take [.word "Temporal",.dot,.word f.name,.dot,.word "from",.lp,.lc,
    .word "year",.comma,.word "month",.colon] t)
  let t ← if f == .yearMonth then some t else take [.comma,.word "day",.colon,.number 1] t
  let t ← utc (f == .zonedDateTime) (← take [.comma] t)
  return (n,← take [.word "calendar",.rc] t)

def rejecting (t : Tokens) :=
  take [.comma,.lc,.word "overflow",.colon,.str (ascii "reject"),.rc,.rp,.semi,.rc,.rp,.semi] t

def throwing (t : Tokens) :=
  (take [.word "assert",.dot,.word "throws",.lp,.word "RangeError",.comma,.lp,.rp] t).bind arrow

def excess (f : Family) (t : Tokens) : Option Overflow := do
  let (a,t) ← invalid f (← take [.lc] (← throwing t))
  let (b,t) ← invalid f (← take [.word "const",.word "constrained",.eq] (← rejecting t))
  let (code,t) ← monthCode (← take [.rp,.semi,.word "assert",.dot,.word "sameValue",.lp,
    .word "constrained",.dot,.word "monthCode",.comma] t)
  let [] ← take [.rp,.semi,.rc] t | none
  return ⟨a,b,code⟩

end JsProof.Test262.TemporalLunarPair
