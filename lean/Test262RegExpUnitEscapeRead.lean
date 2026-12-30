import Test262RegExpUnitEscapeRun
import Test262RegExpTemplateBlocks

/-! A nonempty prefix of exec observations followed by nonempty
assert.throws rows, with no unexamined suffix. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 4800000
namespace JsProof.Test262.RegExpUnitEscape
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World)
open StringFlags (Realm)
open RegExpRawUnits (walk Ticket initial Row)
open RegExpBadFixed (rejected Rejected rejects)
open RegExpDynamicChecks (Extends checks Expected)
abbrev lexAll := RegExpTemplateBlocks.lexAll

def errorRows : Nat → Tokens → Option (List Text)
  | _,[] => some []
  | n+1,ts => do
    let (s,t) ← RegExpRangeEval.step ts
    guard (RegExpBadFixed.parse s).isSome
    return s::(← errorRows n t)
  | _,_ => none

def rows : Nat → Tokens → Option Program
  | n+1,.word "assert"::.dot::.word method::.lp::ts => do
    if method = "throws" then
      let src := [.word "assert",.dot,.word method,.lp] ++ ts
      return ⟨[],← errorRows 128 src⟩
    let (q,rest) ← RegExpRawUnits.statement method ts
    let p ← rows n rest
    return ⟨q::p.valid,p.errors⟩
  | _,_ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts)
  let p ← rows 128 (ts.map Lex.Token.kind)
  guard (!p.valid.isEmpty && !p.errors.isEmpty)
  return p

end JsProof.Test262.RegExpUnitEscape
