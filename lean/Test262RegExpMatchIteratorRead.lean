import Test262RegExpMatchIteratorTerms

/-! The nullish-species helper may be invoked any finite nonempty
number of times. Each call binds its own parameter before the local
regexp and subject declarations. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpMatchIterator
abbrev lexAll := RegExpMatchScan.lexAll
namespace Parser
open TypedArrayBrands (Tokens)
open RegExpWord.Parser (fresh)

def calls (fn : String) (body : Row) : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | k+1,.word name :: .lp :: .word arg :: .rp :: .semi :: tail => do
    guard (fn = name ∧ (arg = "undefined" ∨ arg = "null"))
    let row := {body with change := .species (decide (arg = "null"))}
    return row :: (← calls fn body k tail)
  | _,_ => none

def helper (fn param : String) (ts : Tokens) : Option Program := do
  guard (fresh [] fn ∧ fresh [fn] param)
  let ((r,p),.word base :: .dot :: .word "constructor" :: .gt :: .lc :: .lb ::
      .word "Symbol" :: .dot :: .word "species" :: .rb :: .colon :: .word ref ::
      .rc :: .semi :: rest) ← receiver [fn,param] ts | none
  guard (base = r ∧ param = ref)
  let ((name,s),tail) ← subject [fn,param,r] rest
  let (row,.rc :: xs) ← compare ⟨r,p,name,s⟩ name (.species false) tail | none
  let requests ← calls fn row xs.length xs
  guard (!requests.isEmpty)
  return ⟨requests⟩

def read : Tokens → Option Program
  | .word "function" :: .word fn :: .lp :: .word param :: .rp :: .lc :: xs =>
    helper fn param xs
  | ts => do
    let (row,[]) ← direct ts <|> converted ts | none
    return ⟨[row]⟩

end Parser

def parse (ts : Lex.Tokens) := Parser.read (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpMatchIterator
