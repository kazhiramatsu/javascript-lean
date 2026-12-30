import Test262RegExpReferencesRun

/-! Dense string and undefined arrays, simple data properties and
literal invocations. Special object literal keys are excluded.
A record operand requires a groups property as its counterpart. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpReferences
open Objects
open Values (Text Datum)
open StringScripts (World)
open RegExpMeasured (evaluate Evaluated evaluated)
open PrimitiveHome (key)

open TypedArrayBrands (Tokens Reader)
open RegExpMeasured (expr)
open RegExpDirectional (endAssert)

def fields : Reader Fields
  | .word k::.colon::.text s::.rc::t => do
    guard (StringPattern.Parser.safe k)
    return ([(k,s)],t)
  | .word k::.colon::.text s::.comma::t => do
    guard (StringPattern.Parser.safe k)
    let (tail,rest) ← fields t
    return ((k,s)::tail,rest)
  | _ => none

def operand : Reader Operand
  | .lb::t => do
    let (xs,rest) ← RegExpDirectional.entries t
    return (.literal xs,rest)
  | .lc::t => do
    let (fs,rest) ← fields t
    return (.record fs,rest)
  | t => do
    let (e,rest) ← expr t
    return (.regexp e,rest)

def finish : Operand → Tokens → Option Tokens
  | .record _,.dot::.word "groups"::t => endAssert t
  | .record _,_ => none
  | _,t => endAssert t

def query (s : Option Text) : Reader Row := fun t => do
  let (e,.dot::.word "groups"::.dot::.word field::rest) ← expr t | none
  guard (Realm.scriptIdentifier field)
  let k := Assignments.ascii field
  let q : RegExpGroupView.Query := match s with
    | none => .absent k
    | some v => .value k v
  return (.field e q,← endAssert rest)

end JsProof.Test262.RegExpReferences
