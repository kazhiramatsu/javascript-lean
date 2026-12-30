import Test262RegExpMeasuredRun
import Test262RegExpDirectionalRead
import Test262StringPatternSyntax

/-! A complete literal dispatch, followed by either a direct assertion
or two observations through one immutable-in-use lexical reference. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpMeasured
open Objects
open Values (Text Datum)
open Objects.RegExpMeasured (Term Rule)

open TypedArrayBrands (Tokens Reader)
open RegExpDirectional (entries endAssert)

def expr : Reader Expr
  | .text s::.dot::.word "match"::.lp::.word src::.rp::t => do
    return (⟨.matching,← literal src,s⟩,t)
  | .word src::.dot::.word "exec"::.lp::.text s::.rp::t => do
    return (⟨.exec,← literal src,s⟩,t)
  | _ => none

def saved (name : String) : Reader Goal
  | .word "assert"::.dot::.word "compareArray"::.lp::.word a::.comma::.lb::t => do
    guard (a == name)
    let (ds,tail) ← entries t
    let .word "assert"::.dot::.word "sameValue"::.lp::.word b::.dot::.word "groups"::
      .dot::.word field::.comma::.text value::rest ← endAssert tail | none
    guard (b == name && Realm.scriptIdentifier field)
    return (.saved name ds (Assignments.ascii field) value,← endAssert rest)
  | _ => none

end JsProof.Test262.RegExpMeasured
