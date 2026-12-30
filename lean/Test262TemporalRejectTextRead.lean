import Test262TemporalRejectTextSyntax

/-!
Recognize complete assertions with literal or named arguments.
Both comparison orders must use the same initialized binding.
The for-of binding is scoped to one body.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRejectText
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Site Fixture Row Attempt Live Ready Caught Shared Loaded)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalLex (Reader take word arrow family string)
open TemporalInvalid (Invoked Setup Built text)
open TemporalRejectStrings (Bound beginCall)
open RejectText (duration long repeated numeral)

def finish (ts : Tokens) : Option Tokens := do
  TemporalLex.endTest (← take [.rp] ts)

def direct (ts : Tokens) : Option Program := do
  let alias := do
    let (x,t) ← string (← take [.word "const",.word "arg",.eq] ts)
    pure (x,← take [.semi] t)
  let (f,t) ← family (← beginCall ((alias.map Prod.snd).getD ts))
  let t ← take [.dot,.word "from",.lp] t
  let (x,t) ← match alias with
    | none => string t
    | some (x,_) => do pure (x,← take [.word "arg"] t)
  let [] ← finish t | none
  return ⟨⟨f,.fromString⟩,none,.statements [⟨.literal x,.direct⟩]⟩

def compareOne (first : Bool) (ts : Tokens) : Option (Entry × Tokens) := do
  let t ← take [.word "Temporal",.dot,.word "PlainDateTime",.dot,.word "compare",.lp]
    (← beginCall ts)
  let t ← if first then pure t else take [.word "t1",.comma] t
  let (x,t) ← string t
  let t ← if first then take [.comma,.word "t1"] t else pure t
  return (⟨.literal x,.compare first .bound⟩,← finish t)

def comparisons (ts : Tokens) : Option Program := do
  let (v,t) ← TemporalConstruct.construct (← take [.word "let",.word "t1",.eq] ts)
  let (a,t) ← compareOne false (← take [.semi] t)
  let (b,[]) ← compareOne true t | none
  return ⟨⟨.dateTime,.compare⟩,some ⟨"t1",v⟩,.statements [a,b]⟩

def member (ts : Tokens) : Option Program := do
  let (v,t) ← TemporalConstruct.construct (← take [.word "const",.word "instance",.eq] ts)
  let t ← take [.word "instance",.dot,.word "add",.lp] (← beginCall (← take [.semi] t))
  let (x,t) ← string t
  let [] ← finish t | none
  return ⟨⟨v.family,.add⟩,some ⟨"instance",v⟩,.statements [⟨.literal x,.receiver⟩]⟩

def iteration (ts : Tokens) : Option Program := do
  let (group,t) ← word (← take [.word "const"] ts)
  guard (group = "tests" ∨ group = "invalid")
  let (rows,t) ← TemporalInvalid.Read.rows 80 (← take [.eq,.lb] t)
  let (kind,t) ← word (← take [.word "for",.lp] t)
  guard (kind = "let" ∨ kind = "const")
  let (id,t) ← word t
  guard (id = "string" ∨ id = "input")
  let t ← take [.word "of",.word group,.rp,.lc] t
  let t ← take [.word "Temporal",.dot,.word "Duration",.dot,.word "from",.lp,.word id]
    (← beginCall t)
  let [] ← take [.rc] (← finish t) | none
  return ⟨factory,none,.loop rows⟩

end JsProof.Test262.TemporalRejectText
