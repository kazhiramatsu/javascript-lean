import Test262RegExpShadowInput

/-! Preserve the exact order of observations and mutations. Reject
trailing effects, hidden substitutions and unsupported property paths. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpShadow
abbrev lexAll := RegExpUnicodeScan.lexAll

namespace Parser
open TypedArrayBrands (Tokens Reader)
open PrimitiveHome (key)

def target (result : String) : Reader TargetRef
  | .word x :: .lb :: .decimal i :: .rb :: tail => do
    guard (x = result ∧ i ≤ 65536)
    return (.array (Objects.Assign.indexKey i),tail)
  | .word x :: .dot :: .word "index" :: tail => do
    guard (x = result)
    return (.array Objects.RegExpUnit.indexKey,tail)
  | .word x :: .dot :: .word "groups" :: .dot :: .word k :: tail => do
    guard (decide (x = result) && label k)
    return (.named (key k),tail)
  | _ => none

def assertion (rx result : String) : Reader Statement
  | .word "Object" :: .dot :: .word "getPrototypeOf" :: .lp :: .word x :: .rp ::
      .comma :: .word "Array" :: .dot :: .word "prototype" :: .rp :: .semi :: more => do
    guard (x = result)
    return (.check .proto,more)
  | .word "false" :: .comma :: .word x :: .dot :: .word "hasOwnProperty" ::
      .lp :: .text k :: .rp :: .rp :: .semi :: more => do
    guard (x = result ∧ Objects.Key.string k = Objects.RegExpUnit.groupsKey)
    return (.check (.own false),more)
  | .text expected :: .comma :: .text s :: .dot :: .word "replace" :: .lp :: .word v ::
      .comma :: .text tpl :: .rp :: .rp :: .semi :: more => do
    guard (decide (v = rx) && template tpl)
    return (.substitute ⟨s,tpl,expected⟩,more)
  | token :: .comma :: ts => do
    let d ← match token with
      | .text s => some (Values.Datum.text s)
      | .word "undefined" => some .undef
      | .decimal n => if n ≤ 65536 then some (.number (.ofNat n)) else none
      | _ => none
    let (ref,.rp :: .semi :: more) ← target result ts | none
    return (.check (.property ref d),more)
  | _ => none

def statement (rx result : String) : Reader Statement
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => assertion rx result ts
  | .word "assert" :: .lp :: .word x :: .dot :: .word "hasOwnProperty" :: .lp ::
      .text k :: .rp :: .rp :: .semi :: more => do
    guard (x = result ∧ Objects.Key.string k = Objects.RegExpUnit.groupsKey)
    return (.check (.own true),more)
  | ts => do
    if let some (.gt :: .word "undefined" :: .semi :: more) := reference none ts then
      return (.restore,more)
    let (p,more) ← set none ts
    return (.shared p,more)

def rows (rx result : String) : Nat → Tokens → Option (List Statement)
  | _,[] => some []
  | n+1,ts => do
    let (s,tail) ← statement rx result ts
    return s :: (← rows rx result n tail)
  | _,_ => none

def read (ts : Tokens) : Option Program := do
  let (b,rest) ← source ts
  let ((result,s),tail) ← init b rest
  guard (!tail.isEmpty)
  return ⟨b.source,s,← rows b.rx result tail.length tail⟩

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  guard (Parser.permission ts)
  Parser.read (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpShadow
