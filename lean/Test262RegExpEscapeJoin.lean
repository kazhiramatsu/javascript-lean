import Test262RegExpEscapePrefix
import Test262RegExpEscapeSpelling

/-! This wrapper recovers the existing whole-file proposition.
The original parser and all accepted syntax are unchanged. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpEscapeParts

theorem pass_join {src header body : String} {bs : List Block} {strict : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (spelt : Spells bs body) (chain : Chain 0 [] bs) (read : Parsed beginScope bs) :
    Pass strict (script strict src) :=
  pass_parts bind comment spelt.exact chain read.whole

end JsProof.Test262.RegExpEscapeParts
