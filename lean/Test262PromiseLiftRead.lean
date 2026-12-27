import Test262PromiseLiftReadBrand
import Test262PromiseLiftReadIssue

/-!
Closed scripts only. Every branch consumes all tokens. Names and expected assertion operands are checked in the branch that introduces them.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseLift
def parse (ts : Tokens) : Option File :=
  Read.nullishCases ts <|> Read.wrappers ts <|> Read.fault ts <|>
  Read.assignments ts <|> (Read.helperSymbol ts).bind (Read.group Read.notCallable) <|>
  Read.send ts <|> Read.proxy ts <|> Read.present ts <|>
  Read.getter ts <|> Read.invalidSpecies ts <|> Read.unbranded ts <|>
  Read.wrongBase ts <|> Read.absentStatic ts <|> Read.preempt ts <|>
  Read.wrongConstructor ts <|> Read.inherited ts <|> Read.failedRead ts <|>
  Read.failedConstruction ts <|> Read.constructed ts

end JsProof.Test262.PromiseLift
