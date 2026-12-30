import Test262TemporalStringPrecisionRun

/-!
One receiver, fresh result constants, and one assertion per call.
Property entries are stored newest first so later keys win on a
repeated definition. Template diagnostics allow no substitutions.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStringPrecision
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open Objects.Temporal.Options (Field Step)
open Objects.Temporal.Rounding (Mode)
open Objects.Temporal.StringPrecision (Setting annotation printValue Printed)
open TemporalInvalid (Realm Site Ready Live)
open TemporalPrecision (Entries Bag Pristine Seen)
open TemporalLex (Reader take word string endTest)

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalInvalid.lexAll

def value : Reader V
  | ⟨.js (.number n),_⟩::t => do
    guard (n ≤ 9)
    return (.primitive (.number (.ofNat n)),t)
  | ⟨.js (.str s),_⟩::t => some (.primitive (.text s),t)
  | ⟨.js (.word "undefined"),_⟩::t => some (.undef,t)
  | _ => none

def entries (xs : Entries) : Nat → Reader Entries
  | 0,_ => none
  | fuel+1,ts => do
    if let some t := take [.rc] ts then return (xs,t)
    let (name,t) ← word ts
    let k ← match name with
      | "fractionalSecondDigits" => some Field.fractionalSecondDigits
      | "smallestUnit" => some .smallestUnit
      | "roundingMode" => some .roundingMode
      | "calendarName" => some .calendarName
      | _ => none
    let (v,t) ← value (← take [.colon] t)
    let rest := (k,v)::xs
    if let some t := take [.rc] t then return (rest,t)
    entries rest fuel (← take [.comma] t)

def argument (ts : Tokens) : Option (Bag × Tokens) := do
  if let some t := take [.lp,.rp] ts then
    return (.emptyFunction,← take [.lc,.rc] (← TemporalLex.arrow t))
  let (xs,t) ← entries [] 12 (← take [.lc] ts)
  return (.literal xs,t)

def step (receiver : String) (reserved : List String) : Reader Query := fun ts => do
  let (id,t) ← word (← take [.word "const"] ts)
  guard (["result","result1","result2","result3","result4","result5","result6","result7",
    "explicit1","implicit1","explicit2","implicit2","explicit3","implicit3"].contains id &&
    !reserved.contains id)
  let (bag,t) ← argument (← take [.eq,.word receiver,.dot,.word "toString",.lp] t)
  let t ← take [.rp,.semi,.word "assert",.dot,.word "sameValue",.lp,.word id,.comma] t
  let (expected,t) ← string t
  let t ← TemporalInvalid.message 0 (← take [.comma] t)
  return (⟨id,bag,expected⟩,← take [.rp,.semi] t)

def steps (id : String) (names : List String) : Nat → Tokens → Option (List Query)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (q,t) ← step id names ts
    return q::(← steps id (q.name::names) n t)

def parse (ts : Tokens) : Option Program := do
  let (id,t) ← word (← take [.word "const"] ts)
  guard (["date","yearmonth","monthday","instance","instant","datetime","time","duration"].contains id)
  let (input,t) ← TemporalConstruct.construct (← take [.eq] t)
  let qs ← steps id [id] 18 (← take [.semi] t)
  guard (!qs.isEmpty)
  return ⟨id,input,qs⟩

end JsProof.Test262.TemporalStringPrecision
