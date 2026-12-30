import Test262StringMethodProbeRun
import Test262StringPatternSyntax

set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.StringMethodProbe
open MethodFacts.Parser (guarded path samePath)
open MethodFacts (lengthUnits)

abbrev lexAll := DataViewNumericScan.lexAll

def field : Lex.Kind → Option Bool
  | .word "true" => some true
  | .word "false" => some false
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (StringPattern.Parser.restricted ts)
  let ((.own a,.flag true),t) ← guarded (ts.map Lex.Token.kind) | none
  let ((.length b,.arity n),.word "verifyProperty"::.lp::t) ← guarded t | none
  let (p,.comma::.text k::.comma::.lc::t) ← path t | none
  let ["String","prototype",name] := p.names | none
  guard (samePath a p && samePath b p && k == lengthUnits)
  let .word "writable"::.colon::w::.comma::.word "enumerable"::.colon::e::.comma::t := t | none
  let .word "configurable"::.colon::c::t := t | none
  match t with
  | [.comma,.rc,.rp,.semi] | [.rc,.rp,.semi] => return ⟨name,n,← field w,← field e,← field c⟩
  | _ => none

end JsProof.Test262.StringMethodProbe
