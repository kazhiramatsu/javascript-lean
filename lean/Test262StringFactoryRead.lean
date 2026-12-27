import Test262StringFactoryInputs
import Test262StringLoanRead

/-! Borrowed calls accept one fully checked normal test or catch.
Separate argument expressions never capture the constructor. The
guard's diagnostic is parsed even when its branch is skipped. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 13000

namespace JsProof.Test262.StringFactory
abbrev lexAll := StringLiteralScan.lexAll

namespace Parser
open TypedArrayBrands (Tokens Reader)
open StringScripts.Parser (Scope)
open StringCalls (Method Input)
open BoxedMethod.Parser (literal)

def test (env : Scope) (name : String) : Tokens → Option (Method × List Input × Expected)
  | .word "if" :: .lp :: .word used :: .dot :: .word key :: .lp :: xs => do
    let m ← Method.resolve key
    guard (used = name ∧ key = m.name)
    let (args,.equal true true :: rest) ← StringCoercion.Parser.arguments env (xs.length+1) xs | none
    let (d,.rp :: .lc :: .word "throw" :: .word "new" :: .word "Test262Error" ::
      .lp :: msg) ← literal rest | none
    let [] ← StringLoan.Parser.diagnostic env key msg | none
    return (m,args,.normal (.strict d))
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word used :: .dot ::
      .word key :: .lp :: xs => do
    let m ← Method.resolve key
    guard (used = name ∧ key = m.name)
    let (args,.comma :: rest) ← StringCoercion.Parser.arguments env (xs.length+1) xs | none
    let (d,[.rp,.semi]) ← literal rest | none
    return (m,args,.normal (.same d))
  | ts => do
    let .word "try" :: .lc :: .word "var" :: .word _ :: .gt :: .word _ ::
      .dot :: .word key :: _ := ts | none
    let m ← Method.resolve key
    let (args,guard) ← StringCaught.parse env name m.name ts
    return (m,args,.caught guard)

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  let (build,env,rest) ← Parser.start (StringCalls.Parser.kinds false ts)
  let (m,args,expect) ← Parser.test env build.instanceName rest
  if let .caught g := expect then
    guard (g.result != build.functionName && g.binder != build.functionName)
  return ⟨build,m,args,expect⟩

end JsProof.Test262.StringFactory
