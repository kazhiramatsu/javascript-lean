import Test262RegExpNamedSeparatorRun

/-! Share the direct split grammar. Require the named-capture grammar
on every unflagged separator. Empty alternatives, nested captures and
a repeated name within one alternative are rejected. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1800000
namespace JsProof.Test262.RegExpNamedSeparator
open Objects
open Values (Text Datum)
open StringScripts (World State getter)
open StringFlags (Realm create)
open RegExpTextSeparator (Source)

def allowed (r : Row) := (RegExpLabel.compile r.separator []).isSome

def parse (tokens : Lex.Tokens) : Option Program := do
  let rows ← RegExpTextSeparator.parse tokens
  guard (rows.all allowed)
  return rows

abbrev lexAll := RegExpUnicodeScan.lexAll

end JsProof.Test262.RegExpNamedSeparator
