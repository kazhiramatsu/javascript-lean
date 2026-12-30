import Test262TemporalOffsetTypesCase

/-!
Keep the conditional error constructor and the full nested loop in
the token stream. Numeric separators are accepted within BigInt literals.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOffsetTypes
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRelativeReject (Method Action)
open TemporalInvalid (Realm Site Ready)
open TemporalTypes (TypeErrorInfo Global Caught Fault Part)
open TemporalCalendar (Sample Make)
open TemporalRound (Held Created Point)
open GeneratorMeta (V key ascii)
open TemporalZoneTypes (Plain Encoded encoded)

abbrev Tokens := TemporalLex.Tokens
open TemporalLex (Reader word take arrow family string)
open TemporalInfinity (mark template)

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | fuel+1,line,'|'::'|'::t => do
    return ⟨.js (.word "#either"),line⟩ :: (← scan fuel false t)
  | fuel+1,line,'!'::'='::'='::t => do
    return ⟨.js (.word "#different"),line⟩ :: (← scan fuel false t)
  | fuel+1,line,'?'::t => do
    return ⟨.js (.word "#choice"),line⟩ :: (← scan fuel false t)
  | fuel+1,line,'`'::cs => do
    let (s,t) ← template [] cs
    return ⟨.js (.word (mark s)),line⟩ :: (← scan fuel false t)
  | fuel+1,line,c::cs => do
    if let some (n,t) := TemporalInvalid.big c cs then
      return ⟨.big n,line⟩ :: (← scan fuel false t)
    let (p,t) ← Runtime.Lex.read false line c cs
    match p with
    | .space next => scan fuel next t
    | .symbol k => return ⟨.js k,line⟩ :: (← scan fuel false t)

def lexAll (s : String) : Result Tokens :=
  match scan (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported offset argument test token"


namespace Parser

def counts (name : String) (n : Nat) :=
  take [.word "const",.word name,.eq,.word "new",.word "Temporal",.dot,.word "Duration",
    .lp,.number 0,.comma,.number 1,.comma,.number 0,.comma,.number n,.rp,.semi]

def headOf (ts : Tokens) : Option (List Entry × List Text × Tokens) := do
  if let some t := counts "d1" 280 ts then
    return ([.relative .compare],[],← counts "d2" 281 t)
  let t ← take [.word "const",.word "timeZone",.eq,.str (ascii "UTC"),.semi] ts
  if let some u := take [.word "const",.word "offsetOptions",.eq] t then
    let (opts,u) ← TemporalZoneBag.Reader.array u
    return ([.zoned .create],opts,← take [.semi] u)
  let (name,t) ← word (← take [.word "const"] t)
  let (family,t) ← word (← take [.eq,.word "new",.word "Temporal",.dot] t)
  if family = "Duration" then
    guard (name = "instance")
    let t ← take [.lp,.number 1,.comma,.number 0,.comma,.number 0,.comma,.number 0,
      .comma,.number 24,.rp,.semi] t
    return ([.relative .round,.relative .total],[],t)
  guard (family = "ZonedDateTime")
  let ⟨.big n,_⟩::t ← take [.lp] t | none
  let t ← take [.comma,.word "timeZone",.rp,.semi] t
  if name = "datetime" then
    guard (n = 1000000000987654321)
    return ([.zoned .compare],[],t)
  guard (name = "instance" ∧ n = 0)
  return ([.zoned .equal,.zoned .since,.zoned .until],[],t)

def data : Nat → Reader (List Sample)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let some tail := take [.rb,.semi] ts then return ([],tail)
    let (a,t) ← TemporalCalendar.Parser.sample ts
    if let some tail := take [.rb,.semi] t then return ([a],tail)
    let (as_,t) ← data n (← take [.comma] t)
    return (a::as_,t)

def binding (b : Entry) (ts : Tokens) : Option Tokens := do
  let name := match b with
    | .relative _ => "relativeTo"
    | _ => "arg"
  let t ← take [.word "const",.word name,.eq,.lc,.word "year",.colon,.number 2021,.comma,
    .word "month",.colon,.number 10,.comma,.word "day",.colon,.number 28,.comma,
    .word "offset",.comma,.word "timeZone"] ts
  let t ← if b = Entry.relative .compare then take [.colon,.str (ascii "UTC")] t else some t
  take [.rc,.semi] t

end Parser

end JsProof.Test262.TemporalOffsetTypes
