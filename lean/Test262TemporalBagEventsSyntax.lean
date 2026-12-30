import Test262TemporalBagEventsRead

/-!
Distinguish an epoch getter, the six PlainTime component assertions,
a Duration call, and calendar calls retried with null options. The
receiver, duration reference and operation must agree across the retry.
Clearing a still empty log after the constructor is an identity.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBagEvents
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii)
open TemporalLex (Reader take word string endTest)
open TemporalInvalid (Realm Site Live Ready)
open TemporalTypes (TypeErrorInfo Global)
open TemporalOptions.Read (strings)

inductive Expect where
  | duration
  | time (fields : Time)
  | epoch (ns : Int)
  | civil (options : Bag) (more : Events)
  deriving Repr, Lean.ToExpr

structure Program where
  input : Input
  sub : Bool
  fields : Bag
  expected : Events
  kind : Expect
  deriving Repr, Lean.ToExpr

def Program.site (p : Program) : Site :=
  ⟨p.input.family,if p.sub then .subtract else .add⟩

def civil : Family → Bool
  | .date | .dateTime | .yearMonth | .zonedDateTime => true
  | _ => false

namespace Read

def sign : Reader Bool := fun ts => do
  let (name,t) ← word (← take [.word "instance",.dot] ts)
  guard (name == "add" || name == "subtract")
  return (name == "subtract",← take [.lp] t)

def result (family : Family) : Reader Expect := fun ts => do
  if family = .instant then
    let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "result",.dot,
      .word "epochNanoseconds",.comma] ts
    let (.big n,t) ← TemporalConstruct.literal t | none
    return (.epoch n,← endTest t)
  guard (family = .time)
  let t ← take [.word "TemporalHelpers",.dot,.word "assertPlainTime",.lp,.word "result",.comma] ts
  let (xs,t) ← TemporalConstruct.argumentList 8 t
  guard (xs.length = 6 && xs.all (fun v => match v with | .integer _ => v.safe | _ => false))
  return (.time (← TemporalConstruct.time xs),← take [.semi] t)

def plain : Reader Program := fun ts => do
  let (i,t) ← instanceDecl ts
  let (xs,t) ← array "expected" t
  let (b,t) ← bag "fields" (← empty t)
  let (sub,t) ← sign (← binding "result" t)
  let (v,t) ← result i.family (← take [.word "fields",.rp,.semi] t)
  return (⟨i,sub,b,xs,v⟩,← compare "expected" t)

def duration : Reader Program := fun ts => do
  let (xs,t) ← array "expected" ts
  let (b,t) ← bag "fields" (← empty t)
  let (i,t) ← instanceDecl t
  guard (i.family = .duration)
  let (sub,t) ← sign t
  let t ← take [.word "fields",.rp,.semi] t
  return (⟨i,sub,b,xs,.duration⟩,← clear (← compare "expected" t))

def retry : Reader Program := fun ts => do
  let ((xs,more),t) ← combined ts
  let (i,t) ← instanceDecl (← empty t)
  guard (civil i.family)
  let t := (clear t).getD t
  let (name,t) ← word (← take [.word "const"] t)
  guard (name == "fields" || name == "duration")
  let (b,t) ← observer (← take [.eq] t)
  let (opts,t) ← bag "options" (← take [.semi] t)
  let (sub,t) ← sign t
  let t ← take [.word name,.comma,.word "options",.rp,.semi] t
  let t ← clear (← compare "expected" t)
  let (again,t) ← sign (← mustThrow t)
  guard (sub = again)
  let t ← endTest (← take [.word name,.comma,.word "null",.rp] t)
  return (⟨i,sub,b,xs,.civil opts more⟩,← clear (← compare expected t))

end Read

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← Read.plain ts <|> Read.duration ts <|> Read.retry ts | none
  return p

end JsProof.Test262.TemporalBagEvents
