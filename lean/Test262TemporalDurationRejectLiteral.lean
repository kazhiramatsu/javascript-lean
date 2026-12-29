import Test262TemporalDurationRejectProgram

/-!
The duration reader accepts only inert values and own data properties.
It excludes prototype initializers, numeric rounding, and duplicate keys.
An arrow literal must have an empty parameter list and an empty body.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000
namespace JsProof.Test262.TemporalDurationReject
open Objects Objects.Temporal
open Values (Text)
open TemporalInvalid (Realm Site Fixture Ready Live)
open GeneratorMeta (ascii key V)
open TemporalTypes (Part durationKeys Clean Global Fault TypeErrorInfo)
open TemporalLex (Reader take arrow word string)

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalInfinity.lexAll

namespace Read

def number : Reader Int
  | ⟨.js (.number n),_⟩::t => do
    guard (n ≤ 2^53)
    return (n,t)
  | ⟨.js .minus,_⟩::⟨.js (.number n),_⟩::t => do
    guard (0 < n ∧ n ≤ 2^53)
    return (-(n : Int),t)
  | _ => none

def field : Reader Scalar := fun ts => do
  if let some t := take [.word "true"] ts then return (.yes,t)
  let (n,t) ← number ts
  return (.integer n,t)

def fields : Nat → Fields → Reader Fields
  | 0,_,_ => none
  | n+1,xs,ts => do
    if let some t := take [.rc] ts then return (xs,t)
    let (name,t) ← word ts
    guard (name != "__proto__" && !(xs.any fun x => x.1 == name))
    let (v,t) ← field (← take [.colon] t)
    let more := (name,v)::xs
    if let some t := take [.rc] t then return (more,t)
    fields n more (← take [.comma] t)

def shape : Reader Shape := fun ts => do
  if let some t := take [.lc] ts then
    let (xs,t) ← fields 15 [] t
    return (.literal xs,t)
  if let some t := take [.lb,.rb] ts then return (.array,t)
  let t ← arrow (← take [.lp,.rp] ts)
  return (.arrow,← take [.lc,.rc] t)

def argument : Reader Argument := fun ts => do
  if let some (a,t) := shape ts then return (.fresh a,t)
  if let some t := take [.word "undefined"] ts then return (.basic .undef,t)
  if let some t := take [.word "null"] ts then return (.basic .null,t)
  if let some t := take [.word "true"] ts then return (.basic (.flag true),t)
  if let some t := take [.word "false"] ts then return (.basic (.flag false),t)
  if let some t := take [.word "Symbol",.lp,.rp] ts then return (.symbol,t)
  if let some (s,t) := string ts then return (.basic (.text s),t)
  if let some (.big n,t) := TemporalConstruct.literal ts then return (.basic (.big n),t)
  let (n,t) ← number ts
  return (.basic (.number (.ofInt n)),t)

/-- Split at a closing bracket only between complete elements. -/
def items (read : Reader α) : Nat → Reader (List α)
  | 0,_ => none
  | n+1,ts => do
    if let some t := take [.rb] ts then return ([],t)
    let (x,t) ← read ts
    if let some t := take [.rb] t then return ([x],t)
    let (xs,t) ← items read n (← take [.comma] t)
    return (x::xs,t)

end Read

end JsProof.Test262.TemporalDurationReject
