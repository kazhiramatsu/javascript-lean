import Test262RegExpOwnGroupsCheckpoint

/-! The second expression is another new literal. It cannot refer
to caller-provided group objects or an external prototype. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpOwnGroups
open Objects
open Values (Text Datum)
open StringScripts (World State proto getter)
open RegExpMeasured (Literal evaluate Evaluated evaluated)
open TopLevel (Env)
open PrimitiveHome (key)

open RegExpResultProbe (Monitor initial monitor monitored Monitored root rooted Root)

open TypedArrayBrands (Tokens Reader)
open RegExpResultProbe (safe watched suffix directCall)

def binding : Reader String
  | .word "let"::.lc::.word "groups"::.rc::.gt::t => some ("groups",t)
  | .word "let"::.lc::.word "groups"::.colon::.word id::.rc::.gt::t => do
    guard (safe id)
    return (id,t)
  | _ => none

def observation (name : String) : Bool → Reader (String × Expect)
  | false,.word "assert"::.dot::.word "sameValue"::.lp::.text s::.comma::.word ref::
      .dot::.word k::.rp::.semi::t => do
    guard (name == ref && identifier k)
    return ((k,.text s),t)
  | true,.word "assert"::.dot::.word "compareArray"::.lp::.lb::.decimal a::.comma::
      .decimal b::.rb::.comma::.word ref::.dot::.word k::.rp::.semi::t => do
    guard (name == ref && identifier k && a ≤ 9007199254740991 && b ≤ 9007199254740991)
    return ((k,.pair a b),t)
  | _,_ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts)
  let (m,t) ← watched (ts.map Lex.Token.kind)
  guard (m.inherited == Assignments.ascii "groups")
  let (name,t) ← binding t
  guard (!m.names.contains name)
  let (e,t) ← directCall t
  let (d,t) ← suffix e.pattern.rule.indices t
  let ((k,q),rest) ← observation name d t
  let [.word "assert",.dot,.word "sameValue",.lp,.word "null",.comma,
    .word "Object",.dot,.word "getPrototypeOf",.lp,.word ref,.rp,.rp,.semi] := rest | none
  guard (ref == name)
  return ⟨m,name,e,d,k,q⟩

abbrev lexAll := RegExpScan.lexAll

end JsProof.Test262.RegExpOwnGroups
