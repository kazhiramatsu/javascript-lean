import Test262TemporalMoveEval

set_option backward.match.sparseCases false
open JsProof.Test262

def classify (body : String) : String := Id.run do
  let some c := TemporalMove.context body | return "lex"
  let some xs := TemporalMove.chunks c body | return "syntax"
  return if TemporalMove.verify c (xs.toList.map Prod.snd) then "selected" else "execution"
