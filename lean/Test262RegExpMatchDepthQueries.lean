import Test262RegExpMatchDepthTerms

/-! One lexical declaration, followed by comparisons and probes on that
binding. Exclude the additional global names of deepEqual.js. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpMatchDepth
open Objects
open Values (Text Datum)
open StringScripts (World State proto getter)
open RegExpMeasured (Literal evaluate Evaluated evaluated)
open TopLevel (Env)
open PrimitiveHome (key)

open TypedArrayBrands (Reader Tokens)
open RegExpDirectional (endAssert)

def nameAllowed (name : String) :=
  RegExpResultProbe.safe name &&
  !["getOwnPropertyDescriptor","join","stringFromTemplate","escapeKey"].contains name

def selector : Reader Position
  | .lb::.decimal n::.rb::t => do
    guard (n < Arrays.maxLength)
    return (.slot n,t)
  | .dot::.word "groups"::.dot::.word name::t => do
    guard (Realm.scriptIdentifier name)
    return (.group (Assignments.ascii name),t)
  | _ => none

def compareInline (ts : Tokens) : Option (Row × Tokens) := do
  let ((a,b),.comma::t) ← coords ts | none
  let (e,t) ← indexed t
  let (k,rest) ← selector t
  return (.inline a b e k,← endAssert rest)

def query (name : String) : Reader Query
  | .word "assert"::.dot::.word "compareArray"::.lp::t => do
    let ((a,b),.comma::.word base::.dot::.word k::rest) ← coords t | none
    guard (base == name && Realm.scriptIdentifier k)
    return (.named a b (Assignments.ascii k),← endAssert rest)
  | t => do
    let ((k,f),rest) ← RegExpResultProbe.assertion name t
    return (.probe k f,rest)

def queries (name : String) : Nat → Reader (List Query)
  | 0,t => some ([],t)
  | n+1,t => do
    match query name t with
    | none => return ([],t)
    | some (q,r) =>
      let (qs,more) ← queries name n r
      return (q::qs,more)

def declaration (name : String) (ts : Tokens) : Option (Row × Tokens) := do
  guard (nameAllowed name)
  let (e,.dot::.word "groups"::.semi::t) ← indexed ts | none
  let (qs,rest) ← queries name t.length t
  guard (!qs.isEmpty)
  return (.group name e qs,rest)


end JsProof.Test262.RegExpMatchDepth
