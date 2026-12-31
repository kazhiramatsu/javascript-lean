import Test262TemporalInstantInputRows

/-!
Read grouped digits as one token, preserve the BigInt suffix and treat the fractional literal as a decimal before producing a binary64 value. A unary minus cannot appear immediately to the left of an exponentiation operator.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInstantInput
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalLex (Atom Reader take word arrow endTest)
open GeneratorMeta (V key)

abbrev Tokens := TemporalLex.Tokens

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,line,'*'::'*'::cs => do
    return ⟨.js (.word "#pow"),line⟩ :: (← scan n false cs)
  | n+1,line,c::cs => do
    if digit c then
      if let '.'::d::more := cs then
        guard (digit d && !more.head?.any idPart)
        return ⟨.js (.tenths (c.toNat-48) (d.toNat-48)),line⟩ :: (← scan n false more)
      let (k,t) ← if c = '0' then TemporalAccessor.finishNumber 0 cs
        else TemporalAccessor.tailNumber (c.toNat-48) cs
      return ⟨k,line⟩ :: (← scan n false t)
    let (p,t) ← Runtime.Lex.read false line c cs
    match p with
    | .space next => scan n next t
    | .symbol k => return ⟨.js k,line⟩ :: (← scan n false t)

def lexAll (s : String) : JsProof.Result Tokens :=
  match scan (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported Instant argument token"

def positive : Reader Number
  | ⟨.js (.word "Infinity"),_⟩::t => some (.posInfinity,t)
  | ⟨.js (.word "NaN"),_⟩::t => some (.nan,t)
  | ts => TemporalPrecision.Read.number ts

def power : Reader TemporalDayEdge.Expr := fun ts => do
  let (a,t) ← TemporalDayEdge.big ts
  if let some u := take [.word "#pow"] t then
    let (b,u) ← TemporalDayEdge.big u
    guard (b ≤ 256)
    return (.power a b,u)
  return (.literal a,t)

def argument : Reader Argument := fun ts => do
  if let some t := take [.word "Symbol",.lp,.rp] ts then return (.symbol,t)
  if let some t := take [.word "true"] ts then return (.scalar (.flag true),t)
  if let some t := take [.word "false"] ts then return (.scalar (.flag false),t)
  if let some t := take [.word "undefined"] ts then return (.scalar .undef,t)
  if let some t := take [.word "null"] ts then return (.scalar .null,t)
  if let some (s,t) := TemporalLex.string ts then return (.scalar (.text s),t)
  if let some t := take [.minus] ts then
    if let some u := take [.lp] t then
      let (e,u) ← power u
      return (.exact (.neg e),← take [.rp] u)
    if let some (a,u) := TemporalDayEdge.big t then
      return (.exact (.neg (.literal a)),u)
    let (x,t) ← positive t
    return (.scalar (.number x.negate),t)
  if let some (p,t) := power ts then return (.exact p,t)
  let (x,t) ← positive ts
  return (.scalar (.number x),t)

def call : Reader (Entry × Argument) := fun ts => do
  let (entry,t) ← (do
    let t ← take [.word "new",.word "Temporal",.dot,.word "Instant",.lp] ts
    return (Entry.ctor,t)) <|> (do
    let (name,t) ← word (← take [.word "Temporal",.dot,.word "Instant",.dot] ts)
    let how ← match name with
      | "fromEpochMilliseconds" => some Entry.millis
      | "fromEpochNanoseconds" => some Entry.nanos
      | _ => none
    return (how,← take [.lp] t))
  if let some u := take [.rp] t then return ((entry,.scalar .undef),u)
  let (a,t) ← argument t
  return ((entry,a),← take [.rp] t)

end JsProof.Test262.TemporalInstantInput
