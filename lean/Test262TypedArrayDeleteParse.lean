import Test262TypedArrayDeleteRead

/-! The complete source chooses its constructor family, host operation,
descriptor preparation and expected delete completions. No path or
metadata flag participates in the parser. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.TypedArrayDelete
open TypedArrayBrands (Tokens)
open TypedArrayOrdinary.Parser (Keys prefixKeys finishLoop)
open Parser

def readProgram (ts : Tokens) : Option Program := do
  let ((family,factory,maker),xs) ← TypedArrayDetach.Parser.start ts
  guard (family == .numeric || family == .big)
  let (keys,xs) ← prefixKeys xs
  let (inner,xs) ← startLoop keys xs
  let ((initial,names),xs) ← startup xs
  let ((label,shared,data),xs) ← allocation family factory maker xs
  let scope := {inner with view := label}
  let ((writes,off),xs) ← initialWrites scope xs
  let (ops,xs) ← body scope (xs.length+1) xs
  let tail ← finishLoop keys xs
  let sweep := maker.isNone && match tail with | [.rp,.semi] => true | _ => false
  guard (sweep || TypedArrayIndex.Parser.finish maker.isSome tail)
  guard (!(off && (sweep || maker.isSome || shared.isSome)))
  guard (TypedArrayDetach.Parser.distinct ([factory,label] ++ maker.toList ++ shared.toList ++
    names ++ (keys.map Keys.name).toList ++ scope.names))
  guard (ops.any observes)
  return ⟨initial,keys.map Keys.entries,⟨family,maker.isSome,shared.isSome,off,data⟩,sweep,writes,ops⟩

def parse (ts : Lex.Tokens) := readProgram (ts.map Lex.Token.kind)

end JsProof.Test262.TypedArrayDelete
