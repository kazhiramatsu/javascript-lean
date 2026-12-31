import Test262TemporalRelativeTypeRows

/-!
The logical OR and conditional operator retain distinct tokens. Both loops must use the declared receiver, the same method and the same unit. The second always expects TypeError.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRelativeType
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site)
open TemporalTypes (Part Fault TypeErrorInfo)
open TemporalRelativeReject (Action Method Operands)
open TemporalRelativeShape (Installed Call)
open TemporalRelativeCalendar (Scope Other)
open TemporalWrong (Make Sample Row)
open GeneratorMeta (V key ascii)
open RelativeType (requiresDate nonzero calendar largest)
open TemporalRound (Point Held)
open Options (Measure)
variable {S : Type} {w t v z : World S} {i j k fn : ObjectId} {r : Realm} {e : TypeErrorInfo}
  {a : Action} {strict : Bool} {x : V} {d : Duration}

abbrev Tokens := TemporalLex.Tokens
open TemporalLex (Reader word take arrow string)
open TemporalInfinity (mark template)

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | fuel+1,line,'|'::'|'::t => do
    return ⟨.js (.word "#or"),line⟩ :: (← scan fuel false t)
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
  | none => reject "syntax" "unsupported Temporal argument test token"


structure Program where
  input : Input
  method : Method
  unit : Text
  before : List Row
  after : List Row
  deriving Lean.ToExpr

def Program.action (p : Program) : Action := ⟨p.method,p.unit,.string⟩

def check (p : Program) :=
  (duration p.input).any (allowed p.action) && primitives p.before &&
    TemporalRelativeCalendar.nonempty p.after

def block (early : Bool) : Reader (List Row × Method × Text) := fun ts => do
  let name := if early then "primitiveTests" else "typeErrorTests"
  let (rows,t) ← TemporalWrong.Parser.rows 256 (← take [.word "const",.word name,.eq,.lb] ts)
  let t ← take [.word "for",.lp,.word "const",.lb,.word "relativeTo",.comma,.word "description",
    .rb,.word "of",.word name,.rp,.lc,.word "assert",.dot,.word "throws",.lp] t
  let t ← if early then take [.word "typeof",.word "relativeTo",.same,.str (ascii "string"),
      .word "#or",.word "typeof",.word "relativeTo",.same,.str (ascii "undefined"),
      .word "#choice",.word "RangeError",.colon] t
    else some t
  let t ← arrow (← take [.word "TypeError",.comma,.lp,.rp] t)
  let (method,t) ← word (← take [.word "instance",.dot] t)
  let (m,name) ← match method with
    | "round" => some (Method.round,"largestUnit")
    | "total" => some (Method.total,"unit")
    | _ => none
  let (u,t) ← string (← take [.lp,.lc,.word name,.colon] t)
  let msg := if early then "${description} does not convert to a valid ISO string (first argument)"
    else "${description} is not a valid property bag and does not convert to a string"
  let t ← take [.comma,.word "relativeTo",.rc,.rp,.comma,.word (mark msg),.rp,.semi,.rc] t
  return ((rows,m,u),t)

def parse (ts : Tokens) : Option Program := do
  let (("instance",input),t) ← TemporalRelativeShape.declaration (← TemporalCalendar.Parser.zone ts) | none
  let ((before,method,unit),t) ← block true t
  let ((after,next,other),[]) ← block false t | none
  guard (method = next ∧ unit = other)
  return ⟨input,method,unit,before,after⟩

end JsProof.Test262.TemporalRelativeType
