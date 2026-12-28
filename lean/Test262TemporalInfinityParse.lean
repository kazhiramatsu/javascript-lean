import Test262TemporalInfinityRead

/-!
All loop heads are matched before reading the body. The literal
field case has neither a key array nor a prop binding. Consume every
closing delimiter and reject any unaccounted tail.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.TemporalInfinity
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Fixture Live Ready)
open TemporalTypes (Part Bag Clean)
open GeneratorMeta (V key ascii)
open Values (Text Number)

open TemporalLex (Reader word take arrow family string)

namespace Parser

def choices (ts : Tokens) : Option (List Text × Tokens) := do
  let opts := [ascii "constrain", ascii "reject"]
  if let some t := take [.lb,.str (ascii "constrain"),.comma,.str (ascii "reject"),.rb] ts then
    return (opts,← each "overflow" t)
  return ([],ts)

def computed (ts : Tokens) : Option (Option (List Part) × Tokens) := do
  if (take [.lb,.str (ascii "constrain")] ts).isSome then
    return (none,ts)
  if let some t := take [.lb] ts then
    let (ks,t) ← names 16 t
    return (some ks,t)
  return (none,ts)

def single (ts : Tokens) : Option (List Part) := do
  let (s,_) ← word (← take [.lc] ts)
  return [← TemporalTypes.part s]

def body (p : Program) (ts : Tokens) : Option Tokens := do
  let t ← call p false none ts
  if p.site.op = .compare then
    let t ← call p true none t
    let t ← monitored p false "1" t
    monitored p true "2" t
  else monitored p false "" t

def read (ts : Tokens) : Option Program := do
  let (b,t) ← binding ts
  let (xs,t) ← base t
  let t ← take [.lb,.word "Infinity",.comma,.minus,.word "Infinity",.rb] t
  let t ← each "inf" t
  let (fieldNames,t) ← computed t
  let (opts,t) ← choices t
  let (s,args) ← start b t
  let ks ← match fieldNames with
    | none => single args
    | some ks => some ks
  let p : Program := ⟨s,b,xs,fieldNames.isSome,ks,opts,false⟩
  let t ← body p t
  let t ← if opts.isEmpty then some t else done t
  let t ← if p.computed then done t else some t
  let [] ← done t | none
  return p

end Parser

abbrev parse := Parser.read

end JsProof.Test262.TemporalInfinity
