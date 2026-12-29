import Test262TemporalPairEval

set_option backward.match.sparseCases false
open JsProof.Test262

def classify (body : String) : String := Id.run do
  let some c := TemporalDistance.context body | return "lex"
  let some xs := TemporalPair.chunks c body | return "syntax"
  let some p := TemporalPair.assemble (xs.toList.map Prod.snd) | return "syntax"
  return if TemporalPair.verify c p then "selected" else "execution"
