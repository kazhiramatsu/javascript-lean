import Test262TemporalBagEventsSequence
import Test262TemporalTypesError
import Test262TemporalOptionsRead

/-!
Parse the actual object entries, observer labels, skips, log arrays and
comparison operands. No holes, inherited initializers, computed keys
or duplicate properties are admitted. The two arrays used in concat
are kept separate so a later comparison can still use the prefix.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBagEvents
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii)
open TemporalLex (Reader take word string endTest)
open TemporalInvalid (Realm Site Live Ready)
open TemporalTypes (TypeErrorInfo Global)
open TemporalOptions.Read (strings)

abbrev Tokens := TemporalLex.Tokens
def lexAll := TemporalLex.lexAll

namespace Read

def binding (label : String) := take [.word "const",.word label,.eq]

def value : Reader Scalar
  | ⟨.js (.tenths n d),_⟩::ts => do
    let c := n*10+d
    return (.tenth c (← Decimal.ofRatio false c 10),ts)
  | ⟨.js (.word "true"),_⟩::ts => some (.flag true,ts)
  | ⟨.js (.word "false"),_⟩::ts => some (.flag false,ts)
  | ts => do
    let (x,t) ← TemporalConstruct.literal ts
    match x with
    | .integer n => return (.integer n,t)
    | .text s => return (.text s,t)
    | .missing => return (.missing,t)
    | .big _ => none

def entries : Nat → Reader Entries
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let some t := take [.rc] ts then return ([],t)
    let (f,t) ← word ts
    guard (f != "__proto__")
    let (v,t) ← value (← take [.colon] t)
    guard v.safe
    if let some t := take [.rc] t then return ([(ascii f,v)],t)
    let (xs,t) ← entries n (← take [.comma] t)
    guard ((lookup (ascii f) xs).isNone)
    return ((ascii f,v)::xs,t)

def observer : Reader Bag := fun ts => do
  let t ← take [.word "TemporalHelpers",.dot,.word "propertyBagObserver",.lp,
      .word "actual",.comma,.lc] ts
  let (xs,t) ← entries 24 t
  let (label,t) ← string (← take [.comma] t)
  let (direct,t) ← if let some a := take [.comma,.lb] t then strings 24 a else some ([],t)
  let t ← take [.rp] t <|> take [.comma,.rp] t
  return (⟨label,xs,direct⟩,t)

def bag (name : String) : Reader Bag := fun ts => do
  let (b,t) ← observer (← binding name ts)
  return (b,← take [.semi] t)

def instanceDecl : Reader Input := fun ts => do
  let (i,t) ← TemporalConstruct.construct (← binding "instance" ts)
  return (i,← take [.semi] t)

def array (label : String) : Reader Events := fun ts => do
  let (xs,t) ← strings 88 (← take [.lb] (← binding label ts))
  return (xs,← take [.semi] t)

def empty := take [.word "const",.word "actual",.eq,.lb,.rb,.semi]

def clear := take [.word "actual",.dot,.word "splice",.lp,.number 0,.rp,.semi]

def compare (label : String) (ts : Tokens) : Option Tokens := do
  endTest (← take [.word "assert",.dot,.word "compareArray",.lp,.word "actual",.comma,.word label] ts)

def expected := "expectedOpsForPrimitiveOptions"

def combined : Reader (Events × Events) := fun ts => do
  let (early,t) ← array expected ts
  let t ← take [.word expected,.dot,.word "concat",.lp,.lb] (← binding "expected" t)
  let (later,t) ← strings 88 t
  return ((early,later),← take [.rp,.semi] t)

def mustThrow (ts : Tokens) : Option Tokens := do
  TemporalLex.arrow (← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",
    .comma,.lp,.rp] ts)

end Read

end JsProof.Test262.TemporalBagEvents
