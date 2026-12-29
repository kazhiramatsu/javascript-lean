import Test262TemporalUnitOrderProgram
import Test262TemporalPrecisionRead

/-!
Only side-effect-free array literals, two bounded index loops and a
synchronous assertion closure are admitted. The captured unit names
and the receiver direction must match the bindings. Require the
postfix update and arrow tokens on the preceding expression's line.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalUnitOrder
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRound (Point)
open TemporalInvalid (Realm Site Live)
open TemporalOptions (Clean fieldKey)
open Objects.Temporal.Options (Measure Field)
open Objects.Temporal.Rounding (Mode)
open Objects.Temporal.Options (Group)
open Objects.Temporal.UnitOrder
open TemporalPrecision (Source Built Bag Pristine Seen)
open TemporalDelta (Pair site)
open TemporalRound (Held Created)
open GeneratorMeta (V key ascii)

open TemporalLex (Reader take word string arrow)

abbrev Tokens := TemporalLex.Tokens

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | fuel+1,line,'<'::cs => do
    -- No identifier can yield the relational operator's spelling.
    guard (!['=', '<', '!'].contains (cs.head?.getD ' '))
    return ⟨.js (.word "<"),line⟩ :: (← scan fuel false cs)
  | fuel+1,line,c::cs => do
    if let some (n,t) := TemporalInvalid.big c cs then
      return ⟨.big n,line⟩ :: (← scan fuel false t)
    let (p,t) ← Runtime.Lex.read false line c cs
    match p with
    | .space next => scan fuel next t
    | .symbol k => return ⟨.js k,line⟩ :: (← scan fuel false t)

def lexAll (s : String) : JsProof.Result Tokens :=
  match scan (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported Temporal loop token"

def bindings (ts : Tokens) : Option (Source × Source × Tokens) := do
  let (x,t) ← TemporalPrecision.Read.source (← take [.word "const",.word "earlier",.eq] ts)
  let (y,t) ← TemporalPrecision.Read.source (← take [.semi,.word "const",.word "later",.eq] t)
  return (x,y,← take [.semi] t)

def members : Nat → Reader (List Text)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let some t := take [.rb,.semi] ts then return ([],t)
    let (name,t) ← string ts
    if let some u := take [.rb,.semi] t then return ([name],u)
    let (ss,u) ← members n (← take [.comma] t)
    return (name::ss,u)

def post (name : String) (ts : Tokens) : Option Tokens := do
  let ⟨.js .increment,false⟩::t ← take [.semi,.word name] ts | none
  take [.rp,.lc] t

def header (name : String) (start : Nat) (ts : Tokens) : Option Tokens :=
  take [.word "for",.lp,.word "let",.word name,.eq,.number start,.semi,.word name,.word "<"] ts

def direction (ts : Tokens) : Option (Bool × Tokens) := do
  let (recv,t) ← word ts
  let (method,t) ← word (← take [.dot] t)
  let since ← TemporalPrecision.Read.method method
  let (other,t) ← word (← take [.lp] t)
  guard (recv = (if since then "later" else "earlier") ∧
    other = (if since then "earlier" else "later"))
  return (since,← take [.comma,.lc] t)

def parse (ts : Tokens) : Option Program := do
  let (early,late,t) ← bindings ts
  let (ss,t) ← members 11 (← take [.word "const",.word "units",.eq,.lb] t)
  let t ← header "largestIdx" 1 t
  let t ← post "largestIdx" (← take [.word "units",.dot,.word "length"] t)
  let t ← header "smallestIdx" 0 t
  let t ← post "smallestIdx" (← take [.word "largestIdx"] t)
  let t ← take [.word "const",.word "largestUnit",.eq,.word "units",.lb,.word "largestIdx",.rb,
    .semi,.word "const",.word "smallestUnit",.eq,.word "units",.lb,.word "smallestIdx",.rb,
    .semi,.word "assert",.dot,.word "throws",.lp,.word "RangeError",.comma,.lp,.rp] t
  let (since,t) ← direction (← arrow t)
  let [] ← take [.word "largestUnit",.comma,.word "smallestUnit",.rc,.rp,.rp,.semi,.rc,.rc] t | none
  return ⟨⟨early,late,since⟩,ss⟩

end JsProof.Test262.TemporalUnitOrder
