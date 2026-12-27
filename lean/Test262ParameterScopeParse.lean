import Test262ParameterScopeRead

/-!
Direct, static, prototype and inline object calls keep their exact receiver
paths. A generator is resumed once. A setter receives the assigned value.
No probe or comparison is dropped when closing the Script.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ParameterScope
open Values Objects

namespace Read
open Defaults.Read (take beginCheck close)

def path : Target → Tokens → Option Tokens
  | .arrow,ts => take [.rp] ts
  | .expression _,ts => some ts
  | .declared x _,ts => take [.word x] ts
  | .object m,ts => take [.rc,.dot,.word m.name] ts
  | .classMember x assigned isStatic m,ts => do
    let ts ← if assigned then take [.rc,.semi] ts else take [.rc] ts
    let ts ← take [.word x,.dot] ts
    let ts ← if isStatic then some ts else take [.word "prototype",.dot] ts
    take [.word m.name] ts

def actual (setter : Bool) (ts : Tokens) : Option (Option Datum × Tokens) := do
  if setter then
    let (v,tail) ← literal (← take [.eq] ts)
    return (some v,tail)
  let ts ← take [.lp] ts
  if let some tail := take [.rp] ts then return (none,tail)
  let (v,tail) ← literal ts
  return (some v,← take [.rp] tail)

def finish : Target → Tokens → Option Tokens
  | .expression _,ts | .object _,ts => take [.rp,.semi] ts
  | _,ts => take [.semi] ts

def check (ts : Tokens) : Option (Check × Tokens) := do
  let (x,ts) ← name (← beginCheck ts)
  let run := take [.lp,.rp] ts
  let (v,ts) ← literal (← take [.comma] (run.getD ts))
  return (⟨x,run.isSome,v⟩,← close ts)

def checks : Nat → Tokens → Option (List Check)
  | _,[] => some []
  | 0,_ => none
  | fuel+1,ts => do
    let (a,ts) ← check ts
    return a :: (← checks fuel ts)

def update (x : String) (ts : Tokens) : Option (Option Datum × Tokens) := do
  if let some ((y,v),tail) := assignment ts then
    guard (x = y)
    return (some v,tail)
  return (none,ts)

def outer (pre : Option (String × Datum)) (ts : Tokens) :
    Option ((String × Option Datum × Option Datum) × Tokens) := do
  if let some (x,v) := pre then
    let (after,tail) ← update x ts
    return ((x,some v,after),tail)
  let ((x,v),tail) ← declaration ts
  return ((x,none,some v),tail)

def raw (ts : Tokens) : Option Program := do
  let pre := declaration ts
  let (saved,ts) ← probes ((pre.map Prod.snd).getD ts)
  let (t,ts) ← target ts
  let (arg,ts) ← name (← take [.lp] ts)
  let (defaultValue,ts) ← initial (← take [.eq] ts)
  let ts ← bodyStart t (← take [.rp] ts)
  let ((localName,localValue),ts) ← declaration ts
  let (c,ts) ← capture ts
  let (later,ts) ← update localName (← take [.semi] ts)
  let (supplied,ts) ← actual t.setter (← path t (← take [.rc] ts))
  let resume := take [.dot,.word "next",.lp,.rp] ts
  let ts ← finish t (resume.getD ts)
  let ((name,before,after),ts) ← outer (pre.map Prod.fst) ts
  let assertions ← checks 10 ts
  return ⟨name,before,after,saved,t,arg,defaultValue,localName,localValue,c,later,supplied,
          resume.isSome,assertions⟩
end Read

def parse (ts : Tokens) : Option Program := do
  let p ← Read.raw ts
  if p.valid then return p
  none

theorem parsed {ts p} (ok : parse ts = some p) : Read.raw ts = some p ∧ p.valid = true := by
  rw [parse] at ok
  obtain ⟨r,seen,ok⟩ := Defaults.splitBind ok
  change (if r.valid then some r else none) = some p at ok
  split at ok
  · rename_i good
    cases ok
    exact ⟨seen,good⟩
  · cases ok
end JsProof.Test262.ParameterScope
