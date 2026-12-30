import Test262TemporalPrimitiveOptionsRead

/-!
Recognize named and inline option arrays, callbacks and for-of
bodies, and the nested year-month table. Diagnostic expressions may
only inspect the corresponding primitive loop parameter.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPrimitiveOptions
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready text)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalLex (Reader take word string endTest)
open TemporalTypes (TypeErrorInfo Global Clean Bag Stored Sample Attempt Context Available Walk)
open TemporalInvalid (Site New)
open TemporalTypes (wrong parameter)

def label (arg : String) (ts : Tokens) : Option Tokens := do
  if let some t := take [.rp] ts then return t
  let (tag,t) ← word (← take [.comma] ts)
  let labels := ["invalid options (${typeof bad})","bad options (${typeof bad})",
    "unacceptable options (${typeof bad})"]
  guard ((arg = "bad" && (labels.map TemporalInfinity.mark).contains tag) ||
    (arg = "badOption" && tag = TemporalInfinity.mark "${String(badOption)} throws TypeError"))
  take [.rp] t

def test (site : Fixed) (arg : String) (ts : Tokens) : Option (Site × Plan × Tokens) := do
  let (.type,t) ← TemporalTypes.Read.start ts | none
  let (s,p,t) ← data site arg t
  return (s,p,← label arg t)

def callback (site : Fixed) (ts : Tokens) : Option Program := do
  let bound := named "badOptions" ts
  let (xs,t) ← if let some row := bound then pure row else samples 16 (← take [.lb] ts)
  let t ← if bound.isSome then take [.word "badOptions"] t else pure t
  let (arg,t) ← word (← take [.dot,.word "forEach",.lp,.lp] t)
  guard (if bound.isSome then arg = "bad" else arg = "badOption" ∨ arg = "badOptions")
  let t ← TemporalLex.arrow (← take [.rp] t)
  let block := take [.lc] t
  let (s,q,t) ← test site arg (block.getD t)
  let t ← if block.isSome then take [.semi,.rc] t else pure t
  let [] ← take [.rp,.semi] t | none
  return ⟨s,q,xs,false,true⟩

def loop (site : Fixed) (early : Option (List Sample)) (ts : Tokens) : Option Program := do
  let many := match site with | .mixed .. => true | _ => false
  let namedList := if let some xs := early then some (xs,ts) else named "values" ts
  let t := (namedList.map Prod.snd).getD ts
  let outer := [Runtime.Lexeme.word "for",.lp,.word "const",.word "item",.word "of",.word "items",.rp,.lc]
  let t ← if many then take outer t else pure t
  let t ← take [.word "for",.lp,.word "const",.word "badOptions",.word "of"] t
  let (xs,t) ← if let some (xs,_) := namedList then pure (xs,← take [.word "values"] t)
    else samples 16 (← take [.lb] t)
  let (s,q,t) ← test site "badOptions" (← take [.rp,.lc] t)
  let t ← take [.semi,.rc] t
  let [] ← (if many then take [.rc] t else some t) | none
  return ⟨s,q,xs,early.isSome,false⟩

def parse (ts : Tokens) : Option Program := do
  if let some (xs,t) := named "values" ts then
    let (site,t) := (fixed t).getD (.clock,t)
    return ← loop site (some xs) t
  let (site,t) ← fixed ts
  callback site t <|> loop site none t

end JsProof.Test262.TemporalPrimitiveOptions
