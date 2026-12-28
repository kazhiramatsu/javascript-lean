import Test262TemporalWrongRun

/-!
Preserve the conditional expression and both diagnostic substitutions.
Allow UTC by reference only after its literal declaration.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
namespace JsProof.Test262.TemporalWrong
open Objects Objects.Temporal
open TemporalInvalid (Site Realm Fixture Attempt Shared Ready)
open TemporalTypes (Fault Part Bag Global TypeErrorInfo)
open GeneratorMeta (V key ascii)
open Values (Text Datum Number)
open Like (Target Route)
open IntrinsicOwn (HasSlot)

abbrev Tokens := TemporalLex.Tokens
open TemporalLex (Reader word take arrow family string)
open TemporalInfinity (mark template)

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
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

namespace Parser

def fixture (ts : Tokens) : Option (Option Fixture × Tokens) := do
  if let some t := TemporalCalendar.Parser.zone ts then
    if let some t := take [.word "const",.word "other",.eq,.word "new"] t then
      let (.zonedDateTime,t) ← family t | none
      let (.big n,t) ← TemporalConstruct.literal (← take [.lp] t) | none
      let t ← take [.comma,.word "timeZone",.rp,.semi] t
      return (some ⟨"other",⟨.zonedDateTime,[.big n,.text (ascii "UTC")]⟩⟩,t)
  if let some (x,t) := TemporalInvalid.Read.fixture ts then
    guard (x.name = "instance")
    return (some x,t)
  return (none,ts)

def sample (ts : Tokens) : Option (Sample × Tokens) := do
  if let some (f,t) := family ts then
    if let some t := take [.dot,.word "prototype"] t then return (.prototypeOf f,t)
    return (.constructorOf f,t)
  let (v,t) ← TemporalCalendar.Parser.sample ts
  match v with
  | .scalar d => return (.scalar d,t)
  | .symbol => return (.symbol,t)
  | .empty => return (.empty,t)
  | .duration => none

def rows : Nat → Reader (List Row)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let some t := take [.rb,.semi] ts then return ([],t)
    let (v,t) ← sample (← take [.lb] ts)
    let (label,t) ← string (← take [.comma] t)
    let t ← take [.rb] t
    if let some t := take [.rb,.semi] t then return ([⟨v,label⟩],t)
    let (xs,t) ← rows n (← take [.comma] t)
    return (⟨v,label⟩::xs,t)

def start (dynamic : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "assert",.dot,.word "throws",.lp] ts
  let t ← if dynamic then
    take [.word "typeof",.word "arg",.same,.str (ascii "string"),.word "#choice",
      .word "RangeError",.colon,.word "TypeError"] t
    else take [.word "TypeError"] t
  arrow (← take [.comma,.lp,.rp] t)

def noArgument (ts : Tokens) : Option (Site × Tokens) := do
  let (f,t) ← family (← start false ts)
  let t ← take [.dot,.word "from",.lp,.rp,.comma,.str (ascii "no argument"),.rp,.semi] t
  return (⟨f,.fromString⟩,t)

def test (b : Option Fixture) (dynamic : Bool) (ts : Tokens) :
    Option (Site × Attempt × Tokens) := do
  let (s,a,t) ← TemporalInvalid.Read.site b (← start dynamic ts)
  let t ← TemporalCalendar.Parser.description true (← take [.comma] t)
  return (s,a,← take [.rp,.semi] t)

end Parser

end JsProof.Test262.TemporalWrong
