import Test262StringCodeGetterRun

/-! The independent object occurs as the target of defineProperty
and nowhere in a subsequent argument expression or method body. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
namespace JsProof.Test262.StringCodeGetter

abbrev lexAll := RegExpScan.lexAll

def parse (ts : Lex.Tokens) : Option Program := do
  guard (StringCodes.restricted ts)
  let .word "var"::.word name::.gt::.lc::.rc::.semi::.word "Object"::.dot::ts :=
    ts.map Lex.Token.kind | none
  guard (StringCodeAlias.safe name)
  let .word "defineProperty"::.lp::.word used::.comma::.text k::.comma::.lc::.word "get"::
    .colon::.word "function"::.lp::.rp::.lc::ts := ts | none
  guard (name = used)
  let .word "throw"::.word "new"::.word "Test262Error"::.lp::.rp::.semi::.rc::.rc::.rp::
    .semi::tail := ts | none
  guard (!tail.isEmpty)
  return ⟨name,k,← StringCodes.program 24 tail⟩

end JsProof.Test262.StringCodeGetter
