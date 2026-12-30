import Test262TemporalRoundGuardReadCall

/-!
Require the callback to read its own parameter. Diagnostic templates
allow exactly one interpolation of the unmodified unit string. Limit
the outer binding to identifiers disjoint from the loop and builtins.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRoundGuard
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalPrecision (Bag)
open TemporalLex (Reader take word arrow endTest string)
open TemporalInfinity (mark)

namespace Parser

def substitution : List Char → Bool
  | [] => false
  | '$'::cs => cs.take 6 == bytes "{unit}" && !(cs.drop 6).contains '$'
  | _::cs => substitution cs

def marked (msg : String) : Bool :=
  let tag := bytes (mark "")
  (bytes msg).take tag.length == tag && substitution ((bytes msg).drop tag.length)

def loop (name : String) (ts : Tokens) : Option Body := do
  let t ← take [.word "const",.word "units",.eq,.lb] ts
  let (units,t) ← TemporalRoundUnits.inlineUnits 32 t
  let t ← TemporalInfinity.Parser.each "unit" (← take [.semi,.word "units"] t)
  let (.range,t) ← throws t | none
  let t ← take [.word name,.dot,.word "round",.lp,.lc,.word "smallestUnit",
    .colon,.word "unit",.comma,.word "roundingIncrement",.colon] t
  let (n,t) ← TemporalPrecision.Read.number t
  let (msg,t) ← word (← take [.rc,.rp,.comma] t)
  guard (marked msg)
  let [] ← TemporalInfinity.Parser.done (← take [.rp,.semi] t) | none
  return .each units n

end Parser

def parse (ts : Tokens) : Option Program := do
  let (name,t) ← word (← take [.word "const"] ts)
  guard (["instance","inst","dt","zdt","plainTime","time","instant","datetime"].contains name)
  let (x,t) ← Parser.source (← take [.eq] t)
  let t ← take [.semi] t
  let b ← Parser.loop name t <|> Body.list <$> Parser.queries name x.family 32 t
  return ⟨name,x,b⟩

end JsProof.Test262.TemporalRoundGuard
