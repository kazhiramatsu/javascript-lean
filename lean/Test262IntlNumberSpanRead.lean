import Test262IntlNumberSpanHelper

/-!
Check the receiver binding and argument order independently from
the expected result. Require the two declarations of string endpoints
and disallow any numeric conversion on their path.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlNumberSpan
open Values Objects


open Intl.NumberSpan (Site Plan)
open PromiseMethod (Reader take)
open IntlNumeral.Read (rows text)
open IntlSignParts.Read (same)

def partCall (ts : Tokens) : Option (Call × Tokens) := do
  let (v,t) ← numbers (← take [.word "compare",.lp,.word "nf",.dot,.word "formatRangeToParts",.lp] ts)
  let (ps,t) ← rows entry 12 (← take [.rp,.comma,.lb] t)
  return (⟨.whole,v,.parts ps⟩,← take [.rp,.semi] t)

def method (p : Plan) : Words :=
  same ++ [.word (localName p),.dot,.word "formatRange",.lp]

def answer (p : Plan) (v : Pair) (ts : Tokens) : Option (Call × Tokens) := do
  let (s,t) ← text (← take [.rp,.comma] ts)
  return (⟨p,v,.text s⟩,← take [.rp,.semi] t)

def rangeCall (p : Plan) (ts : Tokens) : Option (Call × Tokens) := do
  let (v,t) ← numbers (← take (method p) ts)
  answer p v t

def binding (id : String) : Words := [.word "const",.word id,.eq]

def parse (ts : Tokens) : Option Program := do
  match ts with
  | ⟨.word "function",_⟩::_ =>
    let t ← take (body ++ construct .us .whole) (← generator ts)
    let (a,t) ← partCall t
    let (b,t) ← partCall t
    let (c,[]) ← partCall t | none
    return ⟨.us,[a,b,c]⟩
  | _ =>
    let (l,t) ← first ts
    let (a,t) ← rangeCall .whole t
    let (b,t) ← rangeCall .whole t
    let (c,t) ← rangeCall .signed (← take (construct l .signed) t)
    let (x,t) ← text (← take (construct l .decimal ++ binding "string1") t)
    let (y,t) ← text (← take ([.semi] ++ binding "string2") t)
    let (d,[]) ← answer .decimal (.strings x y) (← take ([.semi] ++ method .decimal ++
      [.word "string1",.comma,.word "string2"]) t) | none
    return ⟨l,[a,b,c,d]⟩
end JsProof.Test262.IntlNumberSpan
