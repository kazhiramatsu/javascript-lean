import Test262StringBoundSplitRun

/-! The initializers use direct references only. Match the unqualified
global read, the expression of the quoted Script, and the live limit
binding. Every declaration, including those inside the if, is fresh. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.StringBoundSplit
open TypedArrayBrands (Tokens Reader)
open StringBoundMatch (opening owner endTry)
open StringBoundGlobal (permit)
open StringSplitTagged (assertion close)
open Values (Text)

def head (ts : Tokens) : Option (String × String × Nat × Tokens) := do
  let (id,.word "var"::.word limit::.gt::.lc::.word "valueOf"::.colon::.word "function"::
    .lp::.rp::.lc::.word "return"::.decimal n::.semi::.rc::.rc::.semi::t) ← opening .split ts | none
  guard (n ≤ 9007199254740991)
  let .word "try"::.lc::.word "toString"::.gt::t := t | none
  let .word "if"::.lp::.word "toString"::.equal true false::t ← endTry (← owner t) | none
  let .rp::.lc::t ← owner t | none
  return (id,limit,n,t)

def initializeNames (id limit : String) : Reader (Names × Text)
  | .word "var"::.word tag::.gt::.word "toString"::.lp::.rp::.semi::
    .word "var"::.word out::.gt::.word target::.lp::.word "eval"::.lp::.text source::.rp::
    .comma::.word arg::.rp::.semi::t => do
    let names : Names := ⟨id,limit,tag,out⟩
    guard (id == target && arg == limit && names.valid && permit source)
    return ((names,source),t)
  | _ => none

def typeTest (id : String) : Reader Text
  | .word "assert"::.dot::.word "sameValue"::.lp::.word "typeof"::.word value::
    .comma::.text want::t => do
    guard (id == value)
    return (want,← close t)
  | _ => none

def observations (out : String) (ts : Tokens) : Option Observation := do
  let (ty,t) ← typeTest out ts
  let .dot::.word "constructor"::.comma::.word "Array"::t ← assertion out t | none
  let .dot::.word "length"::.comma::.decimal n::t ← assertion out (← close t) | none
  let .lb::.decimal i::.rb::.dot::.word "substring"::.lp::.decimal a::.comma::.decimal b::
    .rp::.comma::.text s::t ← assertion out (← close t) | none
  guard (i < 4294967295 && n ≤ 4294967295 && a ≤ 9007199254740991 && b ≤ 9007199254740991)
  let [.rc] ← close t | none
  return ⟨ty,n,i,a,b,s⟩

end JsProof.Test262.StringBoundSplit
