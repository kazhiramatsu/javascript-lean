import Test262Uint8OptionsProgram

/-!
Each call uses the exact option name, reference and counter from its own declaration. All getter and poison bodies are checked through the closing delimiter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Uint8Options
open JsProof.Values JsProof.Objects JsProof.Objects.Uint8Text JsProof.Test262.Uint8Store
open Uint8Guard (Method Config)
open Uint8Encode (Memory Options)

open Uint8Encode (Field Fields)
open Uint8Decode (Request Called Accepted Checked)

open JsProof.Test262.Runtime (Lexeme Tokens)
open Uint8Store.Read
open Uint8Decode.Read (fromCall setCall)
open Uint8Encode.Read (measured throwing accessor)
open Uint8Guard.Read (consume step reset)
namespace Read

def target (store : Bool) : Parser (Option Target) := fun ts => do
  if store then
    let (data,ts) ← newTarget "target" ts
    return (some (.full data),ts)
  else return (none,ts)

def call (store : Bool) := if store then setCall "target" else fromCall

def field (wrapper : Bool) : Parser (Option Text) := fun ts => do
  if wrapper then
    let (v,ts) ← text (← take [.word "Object",.lp] ts)
    return (some v,← take [.rp] ts)
  else return (none,← take [.word "throwyToString"] ts)

def refusal (store wrapper : Bool) (k : Slot) : Parser Refusal := fun ts => do
  let (dst,ts) ← target store (← take Uint8Encode.Read.fail ts)
  let (s,ts) ← text (← take (call store) ts)
  let (v,ts) ← field wrapper (← take [.comma,.lc,.word k.name,.colon] ts)
  let ts ← take ([.rc,.rp,.semi] ++ close) ts
  return (⟨dst,s,v⟩,ts)

def counter : Slot → String
  | .alphabet => "alphabetAccesses"
  | .last => "lastChunkHandlingAccesses"

def object : Slot → String
  | .alphabet => "base64UrlOptions"
  | .last => "strictOptions"

def observe (store : Bool) : Parser Claim := fun ts => do
  if store then
    let (r,ts) ← counts ts
    let (xs,ts) ← expected "target" ts
    return (.result r xs none,ts)
  else
    let (xs,ts) ← expected "arr" ts
    return (.fresh xs,ts)

def allowed (store : Bool) (k : Slot) : Parser Allowed := fun ts => do
  let (v,ts) ← accessor (object k) k.name (step (counter k)) (← take (reset (counter k)) ts)
  let (dst,ts) ← target store ts
  let dest := if store then "result" else "arr"
  let (s,ts) ← text (← take (Uint8Store.Read.bind dest ++ call store) ts)
  let (observations,ts) ← observe store (← take [.comma,.word (object k),.rp,.semi] ts)
  let (n,ts) ← measured (counter k) ts
  return (⟨dst,s,v,observations,n⟩,ts)

def program (store : Bool) (ts : Tokens) : Option Program := do
  let (boxA,t) ← refusal store true .alphabet ts
  let (boxB,t) ← refusal store true .last t
  let (badA,t) ← refusal store false .alphabet (← consume false (throwing "toString called") t)
  let (countA,t) ← measured "toStringCalls" t
  let (badB,t) ← refusal store false .last t
  let (countB,t) ← measured "toStringCalls" t
  let (a,t) ← allowed store .alphabet t
  let (b,[]) ← allowed store .last t | none
  return ⟨boxA,boxB,badA,badB,countA,countB,a,b⟩

end Read

def lex := Uint8Guard.lex
def parse (ts : Tokens) := Read.program (Uint8Guard.Read.has "setFromBase64" ts) ts

end JsProof.Test262.Uint8Options
