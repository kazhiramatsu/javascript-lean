import Test262RegExpGroupOrderCheckpoint

/-! Parse both placements of Object.getOwnPropertyNames. Inline
array literals appear to its left. Saved arrays are compared to a
literal on their right. No other writes may intervene. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpGroupOrder
open Objects
open Values (Text Datum)
open StringScripts (World State proto getter)
open RegExpMeasured (Literal evaluate Evaluated evaluated)
open TopLevel (Env)
open PrimitiveHome (key)

open RegExpResultProbe (Monitor initial monitor monitored Monitored root rooted Root)

open TypedArrayBrands (Tokens Reader)
open RegExpResultProbe (safe watched directCall)
open RegExpDirectional (endAssert)

def list : Reader (List Text)
  | .text s::.rb::t => some ([s],t)
  | .text s::.comma::t => do
    let (ss,rest) ← list t
    return (s::ss,rest)
  | _ => none

def argument (e : RegExpMeasured.Expr) : Reader Source
  | .dot::.word "indices"::.dot::.word "groups"::.rp::t => do
    guard e.pattern.rule.indices
    return (⟨e,true⟩,t)
  | .dot::.word "groups"::.rp::t => some (⟨e,false⟩,t)
  | _ => none

def getNames : Reader Source
  | .word "Object"::.dot::.word "getOwnPropertyNames"::.lp::t => do
    let (e,rest) ← directCall t
    argument e rest
  | _ => none

def first : Reader First
  | .word "assert"::.dot::.word "compareArray"::.lp::.lb::t => do
    let (ks,.comma::t) ← list t | none
    let (s,rest) ← getNames t
    return (⟨none,s,ks⟩,← endAssert rest)
  | .word "let"::.word name::.gt::t => do
    guard (safe name)
    let (s,.semi::.word "assert"::.dot::.word "compareArray"::.lp::.word ref::
      .comma::.lb::t) ← getNames t | none
    guard (name == ref)
    let (ks,rest) ← list t
    return (⟨some name,s,ks⟩,← endAssert rest)
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts)
  let (a,rest) ← first (ts.map Lex.Token.kind)
  let (b,[]) ← watched rest | none
  guard (b.result.alias.isSome && !a.binding.any (fun s => b.names.contains s))
  return ⟨a,b⟩

abbrev lexAll := RegExpScan.lexAll

end JsProof.Test262.RegExpGroupOrder
