import Test262TemporalStringSeriesReadTests

/-!
Consume entire Script bodies. Lexical declarations are disjoint
from the loop variable and from each result name. A constant cannot
be followed by an assignment to the same input.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStringSeries
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalZoneBag (Kind)
open TemporalInvalid (Realm Site Live)
open Objects.Temporal.StringSeries (Point family equal difference Parsed)
open ZoneString (Zone label)
open TemporalLex (Reader take word string arrow)
open TemporalText.Read (expected many)
open TemporalInfinity (mark)

namespace Parser

def sweep (s : Signature) (ts : Tokens) : Option Sweep := do
  let each := take [.word "for",.lp,.word "const",.word "str",.word "of"] ts
  let (xs,t) ← TemporalZone.Read.items 128 (← take [.lb] (each.getD ts))
  if each.isSome then
    let (ps,t) ← assertions s 4 (← take [.rp,.lc] t)
    guard (← take [.rc] t).isEmpty
    return ⟨true,xs,ps⟩
  let t ← take [.dot,.word "forEach",.lp,.lp,.word "str",.rp] t
  let (ps,t) ← assertions s 4 (← take [.lc] (← arrow t))
  guard (← take [.rc,.rp,.semi] t).isEmpty
  return ⟨false,xs,ps⟩

def row (s : Signature) (ts : Tokens) : Option (Row × Tokens) := do
  let (arg,t) ← string (← take [.word "str",.eq] ts)
  let (ps,t) ← assertions s 8 (← take [.semi] t)
  guard !ps.isEmpty
  return (⟨arg,ps⟩,t)

def successive (s : Signature) : Nat → Reader (List Row)
  | 0 => fun ts => some ([],ts)
  | n+1 => fun ts => do
    if let some (a,t) := row s ts then
      let (rs,t) ← successive s n t
      return (a::rs,t)
    return ([],ts)

def inputs (s : Signature) (ts : Tokens) : Option (List Row × Tokens) := do
  if let some t := take [.word "const"] ts then
    let (r,u) ← row s t
    return ([r],u)
  if let some t := take [.word "let"] ts then
    let (rs,u) ← successive s 32 t
    guard (rs.length ≥ 2)
    return (rs,u)
  return ([],ts)

def read (ts : Tokens) : Option Program := do
  let s : Signature := ⟨← zoned ts,← TemporalZoneBag.Reader.method ts⟩
  let (as,t) ← initial s ts
  let (rs,t) ← inputs s t
  if t.isEmpty then return ⟨s,as,rs,none⟩
  let plan ← sweep s t
  return ⟨s,as,rs,some plan⟩

end Parser

abbrev parse := Parser.read

end JsProof.Test262.TemporalStringSeries
