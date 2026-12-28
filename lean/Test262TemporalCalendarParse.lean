import Test262TemporalCalendarRead

/-!
The loop variable must feed the exact property read by the model.
The shorthand timeZone refers only to an earlier literal UTC binding.
Diagnostic templates may interpolate a bound description and nothing
else. Read both comparison operands, including fresh constructions.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
namespace JsProof.Test262.TemporalCalendar
open Objects Objects.Temporal
open TemporalInvalid (Site Realm Fixture Attempt Shared Ready)
open TemporalTypes (Fault Part Bag Global TypeErrorInfo)
open GeneratorMeta (V key ascii)
open Values (Text Datum)

open TemporalLex (take word string arrow Reader)
namespace Parser

def after (data : Bag) (ts : Tokens) : Option (Fields × Tokens) := do
  if let some t := take [.rc,.semi] ts then return (⟨data,false⟩,t)
  let t ← take [.comma,.word "timeZone",.colon,.str (ascii "UTC"),.rc,.semi] ts
  return (⟨data,true⟩,t)

def properties (varName : String) (utc : Bool) (data : Bag) : Nat → Reader Fields
  | 0 => fun _ => none
  | n+1 => fun ts => do
    let (name,t) ← word ts
    if name = "calendar" then
      if varName = "calendar" then return ← after data t
      return ← after data (← take [.colon,.word varName] t)
    let k ← TemporalTypes.part name
    if name = "timeZone" && utc then
      if let some t := take [.comma] t then
        return ← properties varName utc ((k,.text (ascii "UTC"))::data) n t
    let (v,t) ← TemporalTypes.Read.fieldValue (← take [.colon] t)
    if let .int z := v then guard (z.natAbs ≤ 2^53)
    properties varName utc ((k,v)::data) n (← take [.comma] t)

def fields (v : String) (utc : Bool) (ts : Tokens) : Option (Option Fields × Tokens) := do
  if v = "arg" then return (none,ts)
  let t ← take [.word "const",.word "arg",.eq,.lc] ts
  let (bag,t) ← properties v utc [] 10 t
  return (some bag,t)

/-- Reduce text comparisons over the same character lists as the
    scanner. No String slice operation is needed in the kernel. -/
def simpleTail : List Char → List Char → Bool
  | [],rest => !rest.contains '$'
  | _::_,[] => false
  | p::ps,c::cs => p == c && simpleTail ps cs

def description (pairs : Bool) (ts : Tokens) : Option Tokens := do
  if let some (_,t) := string ts then return t
  guard pairs
  let (msg,t) ← word ts
  let intro := TemporalInfinity.mark "${description}"
  guard (simpleTail (bytes intro) (bytes msg))
  return t

def test (b : Option Fixture) (pairs : Bool) (ts : Tokens) :
    Option (Site × Attempt × Fault × Tokens) := do
  let (fault,t) ← TemporalTypes.Read.start ts
  let (s,a,t) ← TemporalInvalid.Read.site b t
  let t ← description pairs (← take [.comma] t)
  return (s,a,fault,← take [.rp,.semi] t)

def read (ts : Tokens) : Option Program := do
  let (pre,t) ← setup ts
  let (v,pairs,t) ← header pre.name t
  let (data,t) ← fields v pre.utc t
  let (s,a,f,t) ← test pre.binding pairs t
  let (more,t) ← if s.op = .compare then do
    let (s',a',f',t') ← test pre.binding pairs t
    guard (TemporalTypes.Read.same s s' && decide (f = f'))
    pure ([a'],t')
  else pure ([],t)
  let [] ← (if pairs then take [.rc] t else TemporalInfinity.Parser.done t) | none
  return ⟨s,pre.binding,pre.early,pairs,pre.data,data,f,a::more⟩

end Parser

abbrev parse := Parser.read

end JsProof.Test262.TemporalCalendar
