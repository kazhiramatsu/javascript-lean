import Test262TemporalTextSyntax

/-!
Tuple shape and callback binding must agree. A string literal never
supplies a dynamic expectedZone reference. Destructuring the description
admits a diagnostic template but no calls or property expressions in it.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalText
open Objects Objects.Temporal
open Values (Text)
open TemporalLex (take word string arrow family Reader)
open TemporalConstruct (Literal)
open TemporalInvalid (Fixture)
open TemporalHelpers (Helper)
open GeneratorMeta (ascii)

abbrev Tokens := TemporalLex.Tokens

def label : List Char → Option (Nat × List Char)
  | [] => none
  | '`'::cs => some (4,cs)
  | '$'::'{'::'d'::'e'::'s'::'c'::'r'::'i'::'p'::'t'::'i'::'o'::'n'::'}'::cs => label cs
  | c::cs => if c != '\\' && c != '$' && c.toNat >= 32 && c.toNat < 127 then label cs else none

def lexAll (s : String) : Result Tokens :=
  match TemporalInvalid.scanWith label (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported ISO example token"

namespace Read

def exampleRow (ts : Tokens) : Option (Example × Tokens) := do
  let (x,t) ← string (← take [.lb] ts)
  let (y,t) ← string (← take [.comma] t)
  if let some t := take [.rb] t then return (⟨x,none,y⟩,t)
  let (z,t) ← string (← take [.comma] t)
  return (⟨x,some y,z⟩,← take [.rb] t)

def examples : Nat → Reader (List Example)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let some t := take [.rb,.semi] ts then return ([],t)
    let (x,t) ← exampleRow ts
    if let some t := take [.rb,.semi] t then return ([x],t)
    let (xs,t) ← examples n (← take [.comma] t)
    return (x::xs,t)

def fixture (ts : Tokens) : Option (Fixture × Tokens) := do
  if let some t := take [.word "const",.word "date",.eq] ts then
    let (v,t) ← TemporalConstruct.construct t
    return (⟨"date",v⟩,← take [.semi] t)
  TemporalInvalid.Read.fixture ts

def setup (ts : Tokens) : Option (Option Fixture × Bool × List Example × Tokens) := do
  let early := fixture ts
  let t ← take [.word "const",.word "tests",.eq,.lb] ((early.map Prod.snd).getD ts)
  let (xs,t) ← examples 65 t
  if let some (b,_) := early then return (some b,true,xs,t)
  if let some (b,t) := fixture t then return (some b,false,xs,t)
  return (none,false,xs,t)

def callback (ts : Tokens) : Option (Bool × Tokens) := do
  let t ← take [.word "tests",.dot,.word "forEach",.lp,.lp,.lb,.word "arg",.comma] ts
  let z := take [.word "expectedZone",.comma] t
  let t ← arrow (← take [.word "description",.rb,.rp] (z.getD t))
  return (z.isSome,← take [.lc] t)

def message (ts : Tokens) : Option Tokens := do
  let t ← take [.comma] ts
  let t ← take [.word (TemporalInvalid.tag 4)] t <|> (string t).map Prod.snd
  take [.rp,.semi] t

/-- Reject a source negative zero rather than treating it as a
    positive zero in SameValue. -/
def expected : Reader Literal
  | ⟨.js .minus,_⟩::⟨.js (.number 0),_⟩::_ => none
  | ts => TemporalConstruct.literal ts

def many : Nat → Reader (List Literal)
  | 0 => fun ts => some ([],ts)
  | n+1 => fun ts => do
    let (v,t) ← expected (← take [.comma] ts)
    let (xs,t) ← many n t
    return (v::xs,t)

def helper (ts : Tokens) : Option (Expect × Tokens) := do
  let (name,t) ← word (← take [.word "TemporalHelpers",.dot] ts)
  let methods : List Helper := [.duration,.date,.dateTime,.time,.monthDay,.yearMonth]
  let fn ← methods.find? (fun h => h.name == name)
  let t ← take [.lp,.word "result"] t
  let (xs,t) ← many fn.arity t
  return (.helper fn xs,← message t)

def same (triples : Bool) (ts : Tokens) : Option (Expect × Tokens) := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "result"] ts
  if let some t := take [.dot] t then
    let (name,t) ← word t
    let t ← take [.comma] t
    if name = "epochNanoseconds" then
      let (.big ns,t) ← expected t | none
      return (.epoch ns,← message t)
    if name = "timeZoneId" && triples then
      return (.zone none,← message (← take [.word "expectedZone"] t))
    let (v,t) ← string t
    let t ← message t
    if name = "timeZoneId" then return (.zone (some v),t)
    guard (name = "calendarId")
    return (.calendar v,t)
  let t ← take [.comma] t
  if let some t := take [.word "true"] t then return (.equality true,← message t)
  if let some t := take [.word "false"] t then return (.equality false,← message t)
  let (.integer n,t) ← expected t | none
  return (.sign n,← message t)

end Read
end JsProof.Test262.TemporalText
