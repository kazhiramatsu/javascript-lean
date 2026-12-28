import Test262TemporalDefaultSyntax

/-!
Retain the callee, the argument declaration and the object-vs-record
distinction. The first use identifies the method and every row must
make the same call. All names belong to disjoint finite sets.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDefault
open Objects Objects.Temporal Objects.Temporal.Constrain
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open TemporalTypes (Part Stored Clean)
open TemporalConstruct (Input Literal)
open Values (Number Text)

open TemporalLex (take word Reader)
namespace Read

def declaration (name : String) := take [.word "const",.word name,.eq]

def result : Reader String := fun ts => do
  let (name,t) ← word (← take [.word "const"] ts)
  guard (["explicit","implicit","implicitEmpty","lambda","fun"].contains name)
  return (name,← take [.eq] t)

def record (name : String) : Reader Parts := fun ts => do
  let (xs,t) ← TemporalTypes.Read.literal (← declaration name ts)
  return (xs,← take [.semi] t)

def receiver : Reader Fixture := fun ts => do
  let (name,t) ← word (← take [.word "const"] ts)
  guard (["date","datetime","monthday","time","yearmonth"].contains name)
  let (input,t) ← TemporalConstruct.construct (← take [.eq] t)
  return (⟨name,input⟩,← take [.semi] t)

def amount : Reader Amount := fun ts => do
  if let some (xs,t) := record "duration" ts then return (.record xs,t)
  let (input,t) ← TemporalConstruct.construct (← declaration "duration" ts)
  return (.instanceOf input,← take [.semi] t)

def env : Reader Source := fun ts => do
  if let some (xs,t) := record "fields" ts then
    let (_,call) ← result t
    let (f,_) ← TemporalLex.family call
    return (.factory f xs,t)
  let (x,t) ← receiver ts
  if let some (d,t) := amount t then
    let (_,call) ← result t
    let (op,_) ← word (← take [.word x.name,.dot] call)
    guard (op == "add" || op == "subtract")
    return (.change x (op == "subtract") d,t)
  if let some (xs,t) := record "fields" t then return (.update x (some xs),t)
  return (.update x none,t)

def argument (src : Source) : Reader (Option Parts) := fun ts => do
  match src with
  | .factory f _ =>
    return (none,← take [.word "Temporal",.dot,.word f.name,.dot,.word "from",.lp,.word "fields"] ts)
  | .update x bag =>
    let t ← take [.word x.name,.dot,.word "with",.lp] ts
    if bag.isSome then return (none,← take [.word "fields"] t)
    let (xs,t) ← TemporalTypes.Read.literal t
    return (some xs,t)
  | .change x sub _ =>
    let name := if sub then "subtract" else "add"
    return (none,← take [.word x.name,.dot,.word name,.lp,.word "duration"] ts)

def option : Reader Form := fun ts => do
  if let some t := take [.rp,.semi] ts then return (.omitted,t)
  let t ← take [.comma] ts
  if let some t := take [.word "undefined",.rp,.semi] t then return (.missing,t)
  if let some t := take [.lc,.rc,.rp,.semi] t then return (.empty,t)
  if let some t := take [.lc,.word "overflow",.colon,.word "undefined",.rc,.rp,.semi] t then
    return (.literal,t)
  let t ← TemporalLex.arrow (← take [.lp,.rp] t)
  return (.arrow,← take [.lc,.rc,.rp,.semi] t)

end Read

end JsProof.Test262.TemporalDefault
