import Test262TemporalWrongRead

/-!
Use one operation for both tables, both compare positions, the
optional preliminary assertion and all calls with overflow options.
Reject extra statements and unresolved template substitutions.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
namespace JsProof.Test262.TemporalWrong
open Objects Objects.Temporal
open TemporalInvalid (Site Realm Fixture Attempt Shared Ready)
open TemporalTypes (Fault Part Bag Global TypeErrorInfo)
open GeneratorMeta (V key ascii)
open Values (Text Datum Number)
open Like (Target Route)
open IntrinsicOwn (HasSlot)

open TemporalLex (word take arrow family)
open TemporalInfinity (mark)
namespace Parser

def message (dynamic : Bool) :=
  if dynamic then "${description} does not convert to a valid ISO string with options ${options}"
  else "${description} is not a valid property bag and does not convert to a string with options ${options}"

def inner (s : Site) (dynamic : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "for",.lp,.word "const",.word "options",.word "of",.lb,
    .word "undefined",.comma,.lc,.word "overflow",.colon,.str (ascii "constrain"),.rc,
    .comma,.lc,.word "overflow",.colon,.str (ascii "reject"),.rc,.rb,.rp,.lc] ts
  let (f,t) ← family (← start dynamic t)
  guard (s.family = f ∧ s.op = .fromString)
  take [.dot,.word "from",.lp,.word "arg",.comma,.word "options",.rp,.comma,
    .word (mark (message dynamic)),.rp,.semi,.rc] t

def group (b : Option Fixture) (dynamic : Bool) (ts : Tokens) : Option (Site × Group × Tokens) := do
  let name := if dynamic then "primitiveTests" else "typeErrorTests"
  let t ← take [.word "const",.word name,.eq,.lb] ts
  let (xs,t) ← rows 24 t
  let t ← take [.word "for",.lp,.word "const",.lb,.word "arg",.comma,.word "description",
    .rb,.word "of",.word name,.rp,.lc] t
  let (s,a,t) ← test b dynamic t
  let (more,t) ← if s.op = .compare then do
    let (s',a',t) ← test b dynamic t
    guard (TemporalTypes.Read.same s s')
    pure ([a'],t)
  else pure ([],t)
  let options := inner s dynamic t
  return (s,⟨xs,a::more,options.isSome⟩,← take [.rc] (options.getD t))

def read (ts : Tokens) : Option Program := do
  let (b,t) ← fixture ts
  let pre := noArgument t
  let (s,a,t) ← group b true ((pre.map Prod.snd).getD t)
  if let some (first,_) := pre then guard (TemporalTypes.Read.same s first)
  let (s',b',[]) ← group b false t | none
  guard (TemporalTypes.Read.same s s')
  let route ← TemporalNumeric.route s
  return ⟨s,b,route,pre.isSome,a,b'⟩

end Parser

abbrev parse := Parser.read

end JsProof.Test262.TemporalWrong
