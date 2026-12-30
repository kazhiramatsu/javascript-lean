import Test262TemporalJsonRenderRead

/-!
Parse two-element destructuring and the two calls in order. The first
call supplies no arguments. The second passes the options Proxy. Its
get trap body must be a throw and cannot start with a line break.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalJsonRender
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready text)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalLex (Reader take word string endTest)

def entry (ts : Tokens) : Option (Row × Tokens) := do
  let (input,t) ← TemporalConstruct.construct (← take [.lb] ts)
  let (s,t) ← string (← take [.comma] t)
  return (⟨.direct input,s⟩,← take [.rb] t)

def entries : Nat → Reader (List Row)
  | 0,_ => none
  | fuel+1,ts => do
    if let some t := take [.rb] ts then return ([],t)
    let (x,t) ← entry ts
    if let some t := take [.rb] t then return ([x],t)
    let (xs,t) ← entries fuel (← take [.comma] t)
    return (x::xs,t)

def options (ts : Tokens) : Option Tokens := do
  let t ← take [.word "const",.word "options",.eq,.word "new",.word "Proxy",.lp,.lc,
    .rc,.comma,.lc,.word "get",.lp,.rp,.lc,.word "throw"] ts
  let t ← take [.word "new",.word "Test262Error",.lp] (← sameLine t)
  let (_,t) ← string t
  let t ← take [.rp] t
  take [.rc,.rc,.rp,.semi] ((take [.semi] t).getD t)

def assertion (id : String) (withProxy : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word id,.dot,.word "toJSON",.lp] ts
  let t ← if withProxy then take [.word "options"] t else some t
  endTest (← take [.rp,.comma,.word "expected"] t)

def arrayLoop (ts : Tokens) : Option Program := do
  let t ← take [.word "const",.word "tests",.eq,.lb] ts
  let (x::xs,t) ← entries 48 t | none
  let t ← options (← take [.semi] t)
  let (id,t) ← word (← take [.word "for",.lp,.word "const",.lb] t)
  guard (["instant","datetime","time","monthDay","yearMonth"].contains id)
  let t ← take [.comma,.word "expected",.rb,.word "of",.word "tests",.rp,.lc] t
  let [] ← take [.rc] (← assertion id true (← assertion id false t)) | none
  return ⟨x.source.args.family,.json,true,x::xs⟩

def parse (ts : Tokens) : Option Program := arrayLoop ts <|> binding ts

end JsProof.Test262.TemporalJsonRender
