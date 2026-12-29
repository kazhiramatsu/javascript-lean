import Test262TemporalFutureSyntax

/-!
Parse the three argument forms separately. The only interpolation in
these templates is the current lexical binding. The optional receiver
is created before the loop. Neither a diagnostic nor a test path chooses
which argument or which calendar is converted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000
namespace JsProof.Test262.TemporalFuture
open Objects Objects.Temporal
open Values (Text)
open TemporalInvalid (Realm Ready)
open GeneratorMeta (ascii key V)

namespace Read
open TemporalLex (take word family Reader)
open TemporalInfinity (mark)

def receiver (ts : Tokens) : Option (Option TemporalConstruct.Input × Tokens) := do
  if let some t := take [.word "const",.word "okDate",.eq] ts then
    let (arg,t) ← TemporalConstruct.construct t
    return (some arg,← take [.semi] t)
  return (none,ts)

def properties (xs : TemporalTypes.Bag) : Nat → Reader Argument
  | 0 => fun _ => none
  | fuel+1 => fun ts => do
    if let some t := take [.word "calendar",.rc] ts then
      return (.fields xs,t)
    let (name,t) ← word ts
    let k ← TemporalTypes.part name
    let (v,t) ← TemporalTypes.Read.fieldValue (← take [.colon] t)
    if let .int n := v then guard (n.natAbs ≤ 2^53)
    properties ((k,v)::xs) fuel (← take [.comma] t)

def argument (ts : Tokens) : Option (Argument × Tokens) := do
  if let some t := take [.lc] ts then return ← properties [] 7 t
  let (s,t) ← word ts
  if s == mark (annotationStart false ++ "${calendar}]") then return (.annotation false,t)
  guard (s == mark (annotationStart true ++ "${calendar}]"))
  return (.annotation true,t)

def arguments (left : List TemporalConstruct.Literal) : Nat → Reader Argument
  | 0 => fun _ => none
  | fuel+1 => fun ts => do
    if let some t := take [.word "calendar"] ts then
      if let some t := take [.rp] t then return (.position left.reverse [],t)
      let (right,t) ← TemporalConstruct.argumentList 4 (← take [.comma] t)
      return (.position left.reverse right,t)
    let (v,t) ← TemporalConstruct.literal ts
    arguments (v::left) fuel (← take [.comma] t)

def call (b : Option TemporalConstruct.Input) (ts : Tokens) :
    Option (Family × Op × Trial × Tokens) := do
  if let some t := take [.word "new"] ts then
    let (f,t) ← family t
    let (a,t) ← arguments [] 11 (← take [.lp] t)
    return (f,.construct,⟨a,true⟩,t)
  if let some t := take [.word "okDate",.dot] ts then
    let x ← b
    if let some t := take [.word "withCalendar",.lp,.word "calendar",.rp] t then
      return (x.family,.withCalendar,⟨.name,true⟩,t)
    let (a,t) ← argument (← take [.word "equals",.lp] t)
    return (x.family,.equals,⟨a,true⟩,← take [.rp] t)
  let (f,t) ← family ts
  if let some t := take [.dot,.word "from",.lp] t then
    let (a,t) ← argument t
    return (f,.fromString,⟨a,true⟩,← take [.rp] t)
  guard b.isSome
  let t ← take [.dot,.word "compare",.lp] t
  if let some t := take [.word "okDate",.comma] t then
    let (a,t) ← argument t
    return (f,.compare,⟨a,false⟩,← take [.rp] t)
  let (a,t) ← argument t
  return (f,.compare,⟨a,true⟩,← take [.comma,.word "okDate",.rp] t)

def diagnostic (s : String) : Bool :=
  [""," (string)"," (property bag)"," (first argument, string)"," (first argument, property bag)",
    " (second argument, string)"," (second argument, property bag)"].any fun suffix =>
      s == mark ("${calendar} is not yet supported" ++ suffix)

def one (b : Option TemporalConstruct.Input) (ts : Tokens) :
    Option (Family × Op × Trial × Tokens) := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "RangeError",.comma,
    .word "function",.lp,.rp,.lc] ts
  let (f,op,a,t) ← call b t
  let (label,t) ← word (← take [.semi,.rc,.comma] t)
  guard (diagnostic label)
  return (f,op,a,← take [.rp,.semi] t)

def rest (b : Option TemporalConstruct.Input) (f : Family) (op : Op) :
    Nat → Tokens → Option (List Trial)
  | 0,_ => none
  | n+1,ts => do
    if let some [] := take [.rc] ts then return []
    let (g,q,a,t) ← one b ts
    guard (g = f ∧ q = op)
    return a :: (← rest b f op n t)

end Read

def parse (ts : Tokens) : Option Program := do
  let (b,t) ← Read.receiver ts
  let t ← TemporalLex.take [.word "for",.lp,.word "const",.word "calendar",.word "of",
    .word "TemporalHelpers",.dot,.word "NotYetSupportedCalendars",.rp,.lc] t
  let (f,op,a,t) ← Read.one b t
  return ⟨f,op,b,a :: (← Read.rest b f op 5 t)⟩

end JsProof.Test262.TemporalFuture
