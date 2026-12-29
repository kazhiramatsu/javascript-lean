import Test262TemporalDisplayProgram

/-!
Accept complete declarations followed by field checks or a single call
and its assertion. Distinguish a bare read from a method call. The
assertion must reference the binding introduced in the same Script.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDisplay
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm)
open TemporalRound (Point)
open GeneratorMeta (key V ascii)
open Rounding (Civil)
open Projection (Scalar)
open Objects.Temporal.Epoch (wall Local)

open TemporalLex (word take string endTest Reader)
abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalInvalid.lexAll

namespace Parser

def source : Input → Option Source
  | ⟨.instant,[.big n]⟩ => some (.instant n)
  | ⟨.zonedDateTime,[.big n,.text z]⟩ => some (.zoned n z)
  | _ => none

def same (value : String) := take [.word "assert",.dot,.word "sameValue",.lp,.word value]

def fields (name : String) : Nat → Tokens → Option (List Access)
  | 0,_ => none
  | _+1,[] => some []
  | n+1,ts => do
    let (field,t) ← word (← take [.dot] (← same name ts))
    let k ← members.find? (fun k => k.getter && k.name == field)
    let (.integer exp,t) ← TemporalText.Read.expected (← take [.comma] t) | none
    return ⟨k,exp⟩ :: (← fields name n (← endTest t))

def method (name : String) (ts : Tokens) : Option Request := do
  let (out,t) ← word (← take [.word "const"] ts)
  guard (["result","isoString","jsonString","time","pdt"].contains out && out != name)
  let (k,t) ← word (← take [.eq,.word name,.dot] t)
  let t ← take [.lp,.rp,.semi] t
  if k = "toPlainDateTime" ∨ k = "toPlainTime" then
    let (.helper fn xs,[]) ← TemporalLeap.Parser.expect out t | none
    return .copy (k == "toPlainTime") fn xs
  guard (k = "toJSON" ∨ k = "toString")
  let (value,t) ← string (← take [.comma] (← same out t))
  let [] ← endTest t | none
  return .display (k == "toJSON") value

end Parser

def parse (ts : Tokens) : Option Program := do
  let (b,t) ← TemporalEpoch.Parser.declaration ts
  let x ← Parser.source b.input
  if let some q := Parser.method b.name t then return ⟨x,q⟩
  return ⟨x,.assertions (← Parser.fields b.name 12 t)⟩

end JsProof.Test262.TemporalDisplay
