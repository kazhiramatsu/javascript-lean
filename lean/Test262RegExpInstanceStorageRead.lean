import Test262RegExpInstanceStorageProbe

/-! The concrete binding names close the two helper functions over
the intended roles. Each literal assignment uses the whole token.
A catch handler must be empty after comments are removed. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 4300000

namespace JsProof.Test262.RegExpInstanceStorage
open Objects
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open Values (Datum Text Number)
open RegExpExec (lastKey)
open TypedArrayBrands (Tokens)

def statement : Tokens → Option Item
  | [] => some .trivia
  | [.lc] => some .opening
  | [.rc] => some .closing
  | [.word "function",.word "checkDataProperty",.lp,.word "obj",.comma,
      .word "p",.comma,.word "expect",.comma,.word "msg",.rp] => some .beginData
  | [.word "var",.word localName,.gt,.word "Object",.dot,.word "getOwnPropertyDescriptor",
      .lp,.word "obj",.comma,.word "p",.rp,.semi] => do
    guard (localName = "d" ∨ localName = "d2")
    return .snapshot (localName == "d2")
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => same ts
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: ts => defineCall ts
  | [.word "var",.word "choices",.gt,.lb,.lc,.word "msg",.colon,.text s,.comma] => do
    guard (label s)
    return .startChoices s
  | [.word "get",.colon,.word "function",.lp,.rp,.lc,.word "return",.word "new",
      .word "RegExp",.lp,.rp,.semi,.rc,.rc,.comma] => some .ordinary
  | [.lc,.word "msg",.colon,.text s,.comma] => do guard (label s); return .secondChoice s
  | [.word "get",.colon,.word "Function",.lp,.text code,.rp,.rc,.rb,.semi] => do
    guard (code = Assignments.ascii payload)
    return .factory code
  | [.word "function",.word "checkRegExp",.lp,.word "r",.comma,.word "msg",.comma,
      .word "lastIndex",.rp] => some .beginProbe
  | [.word "var",.word "expect",.semi] => some .variable
  | [.word "expect",.gt,.lc,.word "value",.colon,.word "lastIndex",.comma,
      .word "enumerable",.colon,.word "false",.comma,.word "configurable",.colon,
      .word "false",.comma,.word "writable",.colon,.word "true",.rc,.semi] => some .expected
  | [.word "checkDataProperty",.lp,.word "r",.comma,.text field,.comma,.word "expect",
      .comma,.word "msg",.rp,.semi] => do guard (slot field); return .helper
  | .word "checkRegExp" :: .lp :: ts => probeCall ts
  | [.word "for",.lp,.word "var",.word "i",.gt,.decimal 0,.semi,.word "i",.word "<",
      .word "choices",.dot,.word "length",.semi,.word "i",.question,.rp] => some .loop
  | [.word "var",.word "choice",.gt,.word "choices",.lb,.word "i",.rb,.semi] =>
    some .selectChoice
  | [.word "var",.word "msg",.gt,.word "choice",.dot,.word "msg",.semi] => some .message
  | [.word "var",.word "r",.gt,.word "choice",.dot,.word "get",.lp,.rp,.semi] =>
    some .selectReceiver
  | [.word "var",.word "r",.semi] => some .declare
  | [.word "do"] => some .repeatOnce
  | [.word "r",.gt,.word pat,.semi] => do
    guard (RegExpModifier.spelling pat).isSome
    return .command (.newLiteral (.literal pat))
  | [.word "r",.dot,.word "exec",.lp,.text subject,.rp,.semi] =>
    some (.command (.exec subject false))
  | [.word "var",.word "obj",.gt,.word "r",.dot,.word "lastIndex",.gt,.lc,
      .word "valueOf",.colon,.word "function",.lp,.rp,.lc,.word "return",
      .decimal n,.semi,.rc,.rc,.semi] => do
    guard (n ≤ 9007199254740991)
    return .command (.capture n)
  | [.word "r",.dot,.word "lastIndex",.gt,.decimal n,.semi] => do
    guard (n ≤ 9007199254740991)
    return .command (.assign n)
  | [.word "try",.lc,.word "r",.dot,.word "exec",.lp,.text s,.rp,.semi,.rc,
      .word "catch",.lp,.word "e",.rp,.lc,.rc] => some (.command (.exec s true))
  | [.word "while",.lp,.word "Math",.dot,.word "random",.lp,.rp,.word ">",
      .decimal bound,.rp,.semi] => do
    guard (1 ≤ bound ∧ bound ≤ 9007199254740991)
    return .endLoop bound
  | _ => none

def line (s : String) : Option Item := do statement (← lex s)

def chunks (s : String) : Option (Array (String × Item)) := do
  let mut out := #[]
  for row in s.splitOn "\n" do
    out := out.push (row,← line row)
  return out

end JsProof.Test262.RegExpInstanceStorage
