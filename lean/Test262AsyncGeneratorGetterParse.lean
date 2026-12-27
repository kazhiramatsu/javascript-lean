import Test262AsyncGeneratorGetterCompleted
import Test262AsyncGeneratorGetterCatch

set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorGetter
def parse (ts : Tokens) : Option Program :=
  Read.unopened ts <|> Read.completed ts <|> Read.yielding ts

end JsProof.Test262.AsyncGeneratorGetter
