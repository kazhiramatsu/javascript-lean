import Test262DataViewPrimitiveSyntax

/-! Fixed buffer and view, initial byte writes, two non-shadowing
function declarations and all assertions. No unused suffix is accepted. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000

namespace JsProof.Test262.DataViewPrimitive
open TypedArrayBrands (Reader Tokens)

namespace Parser

def stores (view : String) : Nat → Reader (List (Nat × Nat))
  | _,ts@(.word "function" :: _) => some ([],ts)
  | n+1,.word id :: .dot :: .word "setUint8" :: .lp :: .decimal i :: .comma ::
      .decimal v :: .rp :: .semi :: rest => do
    guard (id = view ∧ i ≤ 4096 ∧ v < 256)
    let (more,xs) ← stores view n rest
    return ((i,v) :: more,xs)
  | _,_ => none

def declarations (buf view : String) : Reader Scope
  | .word "function" :: .word poison :: .lp :: .rp :: .lc :: .word "throw" ::
    .word "new" :: .word "Test262Error" :: .lp :: .rp :: .semi :: .rc ::
    .word "function" :: .word custom :: .lp :: .rp :: .lc :: .rc :: rest => do
    let s : Scope := ⟨buf,view,poison,custom⟩
    guard (namesOK s.names)
    return (s,rest)
  | _ => none

def program (ts : Tokens) : Option Program := do
  let .word "var" :: .word buf :: .gt :: xs := ts | none
  let (.buffer size,.semi :: .word "var" :: .word view :: .gt :: xs) ←
    DataViewRange.Parser.init xs | none
  let (.view (.named localName) start length,.semi :: xs) ← DataViewRange.Parser.init xs | none
  guard (buf = localName)
  let (writes,rest) ← stores view xs.length xs
  let (s,rest) ← declarations buf view rest
  let cases ← tests s rest.length rest
  guard (!cases.isEmpty)
  return ⟨s,size,start,length,writes,cases⟩

end Parser

def parse (ts : Lex.Tokens) : Option Program := Parser.program (ts.map Lex.Token.kind)

end JsProof.Test262.DataViewPrimitive
