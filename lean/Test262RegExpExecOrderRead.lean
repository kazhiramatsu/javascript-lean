import Test262RegExpExecOrderSyntax

/-! Captures use exactly text or undefined. Conversion callback bodies
are closed and have no free variables beyond the named called marker. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpExecOrder
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open StringMatchIterator (ctor builtinExec)
open RegExpInstanceStorage (Active natValue)
open RegExpExecMatrix (Signed mark marked boolean)
open RegExpClosures (localVar)
open RegExpExecMatrix (bit signed)

def signal (pre : Option Bool) : Tokens → Option Item
  | .word "called" :: .gt :: .word "true" :: .semi :: .word "throw" :: ts => do
    let (v,[.semi,.rc,.rc,.rp,.semi]) ← signed ts | none
    return .signal pre v
  | _ => none

def body : Tokens → Option Item
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "called" :: .comma ::
    .word b :: .rp :: .semi :: ts => do signal (some (← bit b)) ts
  | ts => signal none ts

def store : Tokens → Option Item
  | [.lc,.word "valueOf",.colon,.lc,.rc,.comma,.word "toString",.colon,.lc,.rc,.rc,.semi] =>
    some (.execute .blocked)
  | [.lc,.word "valueOf",.colon,.word "function",.lp,.rp,.lc,.word "throw",.word "new",
      .word "TypeError",.lp,.rp,.semi,.rc,.rc,.semi] =>
    some (.execute (.attach false .fail))
  | ts => do
    let (v,[.semi]) ← operand ts | none
    return .execute (.write v)

def save : Tokens → Option Item
  | [.word "r",.dot,.word "lastIndex",.gt,.lc,.word "valueOf",.colon,.word "function",.lp,.rp,
      .lc,.word "assert",.dot,.word "sameValue",.lp,.word "true",.comma,.word "false",
      .comma,.text d,.rp,.semi,.rc,.rc,.semi] =>
    if label d then some (.execute (.attach true .unreachable)) else none
  | .lc :: .word "valueOf" :: .colon :: .word "function" :: .lp :: .rp :: .lc ::
    .word "return" :: ts => do
    let (v,[.semi,.rc,.rc,.semi]) ← signed ts | none
    return .execute (.save (.numeric v))
  | _ => none

def elements (acc : List (Option Text)) : Tokens → Option Item
  | .text s :: .comma :: rest => elements (some s :: acc) rest
  | .word "undefined" :: .comma :: rest => elements (none :: acc) rest
  | [.text s,.rb,.rc,.rp,.semi] => some (.captures (some s :: acc).reverse)
  | [.word "undefined",.rb,.rc,.rp,.semi] => some (.captures (none :: acc).reverse)
  | _ => none

def input : Tokens → Option Item
  | [.text s,.rb,.comma] => some (.beforeCheck (.text s))
  | [.lc,.word "toString",.colon,.word "function",.lp,.rp,.lc,.word "called",.gt,
      .word "true",.semi,.word "return",.text s,.semi,.rc,.rc,.rb,.comma] =>
    some (.beforeCheck (.converted s))
  | _ => none

def statement : Tokens → Option Item
  | [] => some .trivia
  | [.lc] => some .opening
  | [.rc] => some .closing
  | [.word "try"] => some .beginTry
  | [.word "catch",.lp,.word "e",.rp] => some .beginCatch
  | [.word "throw",.word "new",.word "Error",.lp,.text d,.rp,.semi] =>
    if label d then some .failTry else none
  | [.word "called",.gt,.word b,.semi] => do return .execute (.setMark (← bit b))
  | [.word "r",.gt,.word s,.semi] => some (.execute (.literal s))
  | .word "r" :: .dot :: .word "lastIndex" :: .gt :: ts => store ts
  | .word "obj" :: .gt :: ts => save ts
  | [.word "res",.gt,.word "r",.dot,.word "exec",.lp,.text s,.rp,.semi] =>
    some (.beforeNull s)
  | .word "res" :: .gt :: .word "r" :: .dot :: .word "exec" :: .lp :: .lc ::
    .word "toString" :: .colon :: .word "null" :: .comma :: .word "valueOf" :: .colon ::
    .word "function" :: .lp :: .rp :: .lc :: ts => body ts
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => same ts
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word "TypeError" :: .comma ::
      .word "function" :: .lp :: .rp :: .lc :: ts => throwsCall ts
  | .word "checkExec" :: .lp :: .text d :: .comma :: .word "r" :: .comma :: .lb :: ts =>
    if label d then input ts else none
  | .lc :: .word "lastIndex" :: .colon :: ts => do
    let (v,[.comma]) ← operand ts | none
    return .cursor v
  | .word "index" :: .colon :: ts => do
    let (n,[.comma]) ← signed ts | none
    return .index n
  | [.word "input",.colon,.text s,.comma] => some (.input s)
  | .word "indexArray" :: .colon :: .lb :: ts => elements [] ts
  | ts => binding ts

def noClose : List Char → Bool
  | [] => true
  | '*' :: '/' :: _ => false
  | _ :: cs => noClose cs

def line (s : String) : Option Item := do
  let cs := bytes s
  guard (!cs.contains '\n')
  match cs with
  | ['/','*'] => some .beginComment
  | [' ','*','/'] => some .endComment
  | ' ' :: '*' :: _ => if noClose cs then some .interior else none
  | _ => statement (← RegExpInstanceStorage.lex s)

def chunks (s : String) : Option (Array (String × Item)) := do
  let mut out := #[]
  for row in s.splitOn "\n" do
    out := out.push (row,← line row)
  return out

end JsProof.Test262.RegExpExecOrder
