import Test262TypedArrayOrdinaryScript

/-! A complete script binds a closed, fresh view in a pinned helper
callback. Symbols cannot escape from one visit to the next. Every use
of a temporary shared prototype slot must restore the initial slot. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000

namespace JsProof.Test262.TypedArrayOrdinary
open TypedArrayBrands (Tokens)
open TypedArrayDetach.Parser (declaration distinct)
open Parser

def readProgram (ts : Tokens) : Option Program := do
  let (keys,xs) ← prefixKeys ts
  let ((outer,setup),xs) ← globals {} (xs.length+1) xs
  let ((family,factory,maker),xs) ← TypedArrayDetach.Parser.start xs
  guard (family == .numeric || family == .big)
  let (inner,xs) ← beginLoop outer keys xs
  let (name,xs) ← declaration xs
  let (data,xs) ← construct family factory maker xs
  let ((final,observed,body),xs) ← instructions {inner with view := name} (xs.length+1) xs
  let tail ← finishLoop keys xs
  let sweep := maker.isNone && match tail with | [.rp,.semi] => true | _ => false
  guard (sweep || TypedArrayIndex.Parser.finish maker.isSome tail)
  guard (distinct ([factory,name] ++ maker.toList ++ (keys.map Keys.name).toList ++ final.names))
  guard observed
  let off := body.any detaches
  guard (!(off && (sweep || maker.isSome)))
  return ⟨setup,keys.map Keys.entries,⟨family,maker.isSome,false,off,data⟩,sweep,body⟩

def parse (ts : Lex.Tokens) := readProgram (ts.map Lex.Token.kind)

end JsProof.Test262.TypedArrayOrdinary
