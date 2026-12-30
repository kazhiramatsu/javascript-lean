import Test262IntlCanonicalSyntax

/-!
Separate indexed reads from compareArray calls. The callback for
private-use tags must return its own tag as the sole expected result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCanonical
open Values Objects


open PromiseMethod (take message)
open IntlConstruction.Read (assertion ascii)
open JsProof.Test262.Runtime (Lexeme)

namespace Read
def two (ts : Tokens) : Option Program := do
  let (first,t) ← array (← take (compare ++ callee ++ [.lp]) ts)
  let (x,t) ← array (← take [.rp,.comma] t)
  let t ← message t
  let (second,t) ← array (← take ([.word "var",.word "locales",.eq] ++ callee ++ [.lp]) t)
  let (y,t) ← array (← take ([.rp,.semi] ++ compare ++ [.word "locales",.comma]) t)
  let [] ← message t | none
  return .direct [⟨.array first,x⟩,⟨.array second,y⟩]

def entry (i : Nat) (t : Tokens) : Option (Text × Tokens) := do
  let ⟨.str s,_⟩::t ← take (assertion ++ [.word "canonicalLocales",.lb,.number i,.rb,.comma]) t | none
  return (s,← message t)

def ordered (ts : Tokens) : Option Program := do
  let (xs,t) ← array (← take ([.word "var",.word "canonicalLocales",.eq] ++ callee ++ [.lp]) ts)
  let t ← message (← take ([.rp,.semi] ++ assertion ++ [.word "canonicalLocales",.dot,.word "length",
    .comma,.number 2]) t)
  let (a,t) ← entry 0 t
  let (b,[]) ← entry 1 t | none
  return .order xs a b

def loop (ts : Tokens) : Option Program := do
  let (xs,t) ← array (← take [.word "var",.word "weirdCases",.eq] ts)
  let [] ← take ([.semi,.word "weirdCases",.dot,.word "forEach",.lp,.word "function",.lp,
    .word "weird",.rp,.lc] ++ compare ++ callee ++ [.lp,.word "weird",.rp,.comma,.lb,
      .word "weird",.rb,.rp,.semi,.rc,.rp,.semi]) t | none
  return .loop xs
end Read

def parse (ts : Tokens) : Option Program :=
  Read.ordered ts <|> Read.two ts <|> Read.main ts <|> Read.loop ts
end JsProof.Test262.IntlCanonical
