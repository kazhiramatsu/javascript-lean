import Test262TemporalFractionalDigitsRun
import Test262TemporalPrecisionRead

/-!
Parse numeric tokens using the standard decimal conversion for
tenths and unary negation for negative inputs. Restrict the receiver
names so that user bindings cannot shadow the intrinsic expressions
or the mutable assertion slot.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFractionalDigits
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open Objects.Temporal.Options (Field Step Decision)
open Objects.Temporal.FractionalDigits (Layout Floor numeric Fixed matchesFixed)
open TemporalInvalid (Realm Site Live Caught)
open TemporalPrecision (Entries Bag Pristine Seen)
open TemporalStringPrecision (Saved site)
open TemporalLex (Reader take word string endTest)

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalInvalid.lexAll

def positive : Reader Number
  | ⟨.js (.word "Infinity"),_⟩::ts => some (.posInfinity,ts)
  | ⟨.js (.word "NaN"),_⟩::ts => some (.nan,ts)
  | ts => TemporalPrecision.Read.number ts

def value : Reader V
  | ⟨.js (.word "undefined"),_⟩::ts => some (.undef,ts)
  | ⟨.js (.str s),_⟩::ts => some (.primitive (.text s),ts)
  | ⟨.js .minus,_⟩::ts => do
    let (x,t) ← positive ts
    return (.primitive (.number x.negate),t)
  | ts => do
    let (x,t) ← positive ts
    return (.primitive (.number x),t)

def entries (xs : Entries) : Nat → Reader Entries
  | 0,_ => none
  | fuel+1,ts => do
    if let some t := take [.rc] ts then return (xs,t)
    let (name,t) ← word ts
    let field ← match name with
      | "fractionalSecondDigits" => some Field.fractionalSecondDigits
      | "smallestUnit" => some .smallestUnit
      | _ => none
    let (x,t) ← value (← take [.colon] t)
    let ys := (field,x)::xs
    if let some u := take [.rc] t then return (ys,u)
    entries ys fuel (← take [.comma] t)

def arg (ts : Tokens) : Option (Bag × Tokens) := do
  if let some t := take [.rp] ts then return (.absent,t)
  if let some t := take [.word "undefined",.rp] ts then return (.missing,t)
  let (fields,t) ← entries [] 6 (← take [.lc] ts)
  return (.literal fields,← take [.rp] t)

def receiver : Reader String := fun ts => do
  let (x,t) ← word ts
  guard (["fewSeconds","zeroSeconds","wholeSeconds","subSeconds","duration","time","instant",
    "datetime","pdt","zdt","threeYears","halfHour","hundredMs","zero","blank","pos","neg",
    "beforeEpoch","afterEpoch","date1","date2","date3"].contains x)
  return (x,t)

def expression : Reader (String × Bag) := fun ts => do
  let (id,t) ← receiver ts
  let (options,t) ← arg (← take [.dot,.word "toString",.lp] t)
  return ((id,options),t)

def same (ts : Tokens) := take [.word "assert",.dot,.word "sameValue",.lp] ts

def result (ts : Tokens) : Option (Text × Tokens) := do
  let (s,t) ← string (← take [.comma] ts)
  return (s,← endTest t)

def line : Reader Line := fun ts => do
  if let some t := take [.word "const"] ts then
    let (id,t) ← receiver t
    let (input,t) ← TemporalConstruct.construct (← take [.eq] t)
    return (.make id input,← take [.semi] t)
  if let some t := same ts then
    let ((id,b),t) ← expression t
    let (s,t) ← result t
    return (.call id ⟨b,some s,.direct⟩,t)
  if let some t := take [.word "assert",.dot,.word "throws",.lp,.word "RangeError",
      .comma,.lp,.rp] ts then
    let ((id,b),t) ← expression (← TemporalLex.arrow t)
    return (.call id ⟨b,none,.direct⟩,← endTest t)
  let decl := take [.word "let"] ts
  let t ← take [.word "string",.eq] (decl.getD ts)
  let ((id,b),t) ← expression t
  let t ← same (← take [.semi] t)
  let (s,t) ← result (← take [.word "string"] t)
  return (.call id ⟨b,some s,if decl.isSome then .declare else .update⟩,t)

def lines : Nat → Tokens → Option (List Line)
  | _,[] => some []
  | 0,_ => none
  | fuel+1,ts => do
    let (l,t) ← line ts
    return l::(← lines fuel t)

def parse (ts : Tokens) : Option Program := do
  let xs ← lines 44 ts
  let .make _ input :: _ := xs | none
  guard (xs.any (fun l => match l with | .call .. => true | _ => false))
  return ⟨input.family,xs⟩

end JsProof.Test262.TemporalFractionalDigits
