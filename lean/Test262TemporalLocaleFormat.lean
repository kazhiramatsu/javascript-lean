import Test262TemporalLocaleFormatRead
import Test262TemporalLocaleFormatRun

/-!
Certify both Script modes from the exact source bytes, distinguishing
the initializer order, optional toInstant conversion and fresh result
bindings. Equality must hold independently of localized text.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalLocaleFormat
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready text)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalLex (Reader take word string endTest)
open Objects.Temporal.LocaleFormat (Host Language Calendar Request Style create format target)
open TemporalStringPrecision (Saved Bound)

def typeProgram (isVar : Bool) (ts : Tokens) : Option Program := do
  let (id,input,t) ← receiver false ts
  let (a,t) ← typed id t
  let more ← if t.isEmpty then pure [] else do
    let (b,[]) ← typed id t | none
    pure [b]
  return ⟨id,isVar,input,.iso,.typed,a::more⟩

def initial (ts : Tokens) : Option (String × Input × Calendar × LocaleArg × Bag × Tokens) := do
  if let some (loc,b,t) := formatter ts then
    let t ← take [.word "const",.lc,.word "calendar",.rc,.eq,.word "defaultFormatter",.dot,
      .word "resolvedOptions",.lp,.rp,.semi,.word "const"] t
    let (id,input,t) ← receiver true t
    return (id,input,.resolved loc.language,loc,b,t)
  let (id,input,t) ← receiver false (← take [.word "const"] ts)
  let (loc,b,t) ← formatter t
  return (id,input,.iso,loc,b,t)

def equalProgram (ts : Tokens) : Option Program := do
  let (id,input,c,loc,b,t) ← initial ts
  let t ← take [.word "const",.word "expected",.eq,.word "defaultFormatter",.dot,
    .word "format",.lp,.word id] t
  let conversion := take [.dot,.word "toInstant",.lp,.rp] t
  let (one,t) ← equalCall id (← take [.rp,.semi] (conversion.getD t))
  let more ← if t.isEmpty then pure [] else do
    let (two,[]) ← equalCall id t | none
    guard (one.result ≠ two.result)
    pure [two]
  return ⟨id,false,input,c,.reference ⟨loc,b,conversion.isSome⟩,one::more⟩

def parse (ts : Tokens) : Option Program := do
  if let some t := take [.word "var"] ts then return ← typeProgram true t
  equalProgram ts <|> typeProgram false (← take [.word "const"] ts)

def Certified (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p ∧ Witness strict p

theorem prove {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Certified strict (script strict src) := by
  have valid : Verified strict p := verified ok strict
  exact ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,valid,realized valid⟩

end JsProof.Test262.TemporalLocaleFormat
