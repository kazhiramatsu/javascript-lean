import Test262TemporalInlineOptionsRead

/-!
Accept two complete calls to the same method. Bind and read each
distinct result name once when the call uses a receiver.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInlineOptions
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Ready Live Fixture)
open TemporalTypes (Part Atom Stored Clean Bag)
open TemporalDefault (Expect Slot Amount)
open Constrain (Form)
open GeneratorMeta (ascii)
open TemporalLex (Reader take word arrow family endTest)
open TemporalHelpers (Helper)
open TemporalText.Read (expected many)

def declaration (name : String) := take [.word "const",.word name,.eq]

def row (s : Subject) (name : String) (ts : Tokens) : Option (Row × Tokens) := do
  if s.site.op.proto then
    let (args,form,t) ← call s (← declaration name ts)
    let (kind,t) ← openTest (← take [.semi] t)
    let (out,t) ← closeTest kind (← take [.word name] t)
    return (⟨args,form,out⟩,t)
  let (kind,t) ← openTest ts
  let (args,form,t) ← call s t
  let (out,t) ← closeTest kind t
  return (⟨args,form,out⟩,t)

def select (ts : Tokens) : Option (Subject × Tokens) := do
  if let some t := declaration "instance" ts then
    let (x,t) ← TemporalConstruct.construct t
    let t ← take [.semi] t
    let (name,_) ← word (← take [.word "instance",.dot] (← declaration "result1" t))
    let op ← match name with
      | "add" => some TemporalInvalid.Op.add
      | "subtract" => some .subtract
      | "with" => some .withFields
      | "toZonedDateTime" => some .toZonedDateTime
      | _ => none
    return (.member x op,t)
  let (_,t) ← openTest ts
  let (f,t) ← family t
  let (name,_) ← word (← take [.dot] t)
  if name = "compare" ∧ f = .duration then return (.compare,ts)
  guard (name = "from")
  return (.factory f,ts)

def parse (ts : Tokens) : Option Program := do
  let (s,t) ← select ts
  let (a,t) ← row s "result1" t
  let (b,[]) ← row s "result2" t | none
  return ⟨s,a,b⟩

end JsProof.Test262.TemporalInlineOptions
