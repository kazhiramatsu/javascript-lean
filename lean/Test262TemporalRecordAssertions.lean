import Test262TemporalRecordInput

/-!
Bind each assertion to the exact const it reads. Treat bare diagnostic
strings as inert. The only accepted template substitutions are bound
calendar strings and the known, freshly created argument record.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.TemporalRecord
open Objects Objects.Temporal
open TemporalInvalid (Site Realm Fixture Attempt Operand Shared Ready)
open TemporalTypes (Part Bag Global TypeErrorInfo Clean Stored)
open TemporalWrong (Printable)
open TemporalText (Bound Expect)
open GeneratorMeta (V key ascii)
open Values (Text Datum)

open TemporalLex (Reader word take arrow string family)
open TemporalTypes.Read (same)
open TemporalText.Read (expected many)
open TemporalInfinity (mark)
open TemporalHelpers (Helper)
namespace Parser

def interpolation (name : String) (msg : String) : Bool :=
  let label := mark ("Calendar created from string \"$" ++ "{" ++ name ++ "}\"")
  [""," (first argument)"," (second argument)"].any fun suffix => msg == label ++ suffix

def message (bound : Bool) (ts : Tokens) : Option (Bool × Tokens) := do
  let t ← take [.comma] ts
  if let some (_,t) := string t then return (false,← take [.rp,.semi] t)
  let (msg,t) ← word t
  let arg := interpolation "arg" msg
  guard (arg || (bound && interpolation "calendar" msg))
  return (arg,← take [.rp,.semi] t)

def helper (bound : Bool) (id : String) (ts : Tokens) : Option (Assertion × Tokens) := do
  let (name,t) ← word (← take [.word "TemporalHelpers",.dot] ts)
  let methods : List Helper := [.duration,.date,.dateTime,.time,.monthDay,.yearMonth]
  let fn ← methods.find? (fun h => h.name == name)
  let t ← take [.lp,.word id] t
  let (xs,t) ← many fn.arity t
  let (arg,t) ← message bound t
  return (⟨.helper fn xs,arg⟩,t)

def ordinary (ts : Tokens) : Option (Expect × Tokens) := do
  if let some t := take [.dot,.word "calendarId",.comma] ts then
    let (x,t) ← string t
    return (.calendar x,t)
  let t ← take [.comma] ts
  if let some t := take [.word "true"] t then return (.equality true,t)
  if let some t := take [.word "false"] t then return (.equality false,t)
  let (.integer n,t) ← expected t | none
  return (.sign n,t)

def assertion (bound : Bool) (id : String) (ts : Tokens) : Option (Assertion × Tokens) := do
  if let some hit := helper bound id ts then return hit
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word id] ts
  let (value,t) ← ordinary t
  let (arg,t) ← message bound t
  return (⟨value,arg⟩,t)

def step (pre : Setup) (id : String) (ts : Tokens) : Option (Site × Step × Tokens) := do
  let t ← take [.word "const",.word id,.eq] ts
  let (s,a,t) ← TemporalInvalid.Read.site pre.fixture t
  let (one,t) ← assertion pre.bound id (← take [.semi] t)
  if let some (two,t) := assertion pre.bound id t then return (s,⟨a,[one,two]⟩,t)
  return (s,⟨a,[one]⟩,t)

def steps (pre : Setup) (ts : Tokens) : Option (Site × List Step × Tokens) := do
  if let some (s,a,t) := step pre "result" ts then return (s,[a],t)
  let (s,a,t) ← step pre "result1" ts
  let (s',b,t) ← step pre "result2" t
  guard (s.op = .compare ∧ same s s')
  return (s,[a,b],t)

end Parser

end JsProof.Test262.TemporalRecord
