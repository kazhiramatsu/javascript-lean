import Test262SmFinallyDriver
import Test262AsyncFromSyncSyntax
import Test262FunctionAliasChunk

/-!
The parser limits nesting to eighteen statement levels and accepts up to 64 instructions. It consumes the whole Script, including catches and both assertions. The normal ASI check is mandatory when an assignment ends without a semicolon.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmFinally
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight numberToken booleanToken finish)
def lex := FunctionAlias.lex

abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

def literal (f : Nat → Code) (ts : Tokens) : Option (Code × Tokens) := do
  let (n,ts) ← numberToken (← tight ts)
  pure (f n,← take [.semi] ts)

def block (stmt : Reader Code) (ts : Tokens) : Option (Code × Tokens) := do
  let ts ← take [.lc] ts
  if let some rest := take [.rc] ts then return (.skip,rest)
  let (a,rest) ← stmt ts
  if let some tail := take [.rc] rest then return (a,tail)
  let (b,tail) ← literal .ret (← take [.word "return"] rest)
  return (.seq a b,← take [.rc] tail)

def single (k : Reader Code) (ts : Tokens) : Option (Code × Tokens) := do
  if let some tail := take [.word "try"] ts then
    let (body,more) ← block k tail
    if let some cleanup := take [.word "finally"] more then
      let (after,last) ← block k cleanup
      return (.protect body after,last)
    let tail ← take [.word "catch",.lp,.word "e",.rp,.lc,.rc] more
    return (.recover body,tail)
  if let some tail := take [.word "do"] ts then
    let (a,more) ← k tail
    let rest ← take [.word "while",.lp] more
    let rest ← (take [.word "false"] rest <|> take [.number 0] rest)
    return (.once a,← take [.rp,.semi] rest)
  if let some tail := take [.word "L",.colon] ts then
    let (a,more) ← k tail
    return (.label a,more)
  if let some tail := take [.word "break"] ts then
    if let some rest := take [.semi] tail then return (.jump .stop,rest)
    return (.jump .named,← take [.word "L",.semi] (← tight tail))
  if let some tail := take [.word "continue",.semi] ts then return (.jump .again,tail)
  if let some tail := take [.word "return"] ts then return ← literal .ret tail
  if let some tail := take [.word "throw"] ts then return ← literal .raise tail
  literal .emit (← take [.word "yield"] ts)

def statement : Nat → Reader Code
  | 0 => fun _ => none
  | n+1 => single (statement n)

def reset (ts : Tokens) : Reset × Tokens :=
  let names := [Lexeme.word "caught",.eq,.word "false",.semi]
  match take (.word "var" :: names) ts with
  | some tail => (.declare,tail)
  | none => match take names ts with
    | some tail => (.clear,tail)
    | none => (.keep,ts)

def opening (ts : Tokens) : Option (Action × Tokens) := do
  let ts ← take [.word "f",.eq,.word "function",.star,.lp,.rp] ts
  let (c,ts) ← block (statement 18) ts
  let (r,ts) := reset (← finish ts)
  pure (.begin c r,← take [.word "g",.eq,.word "f",.lp,.rp,.semi] ts)

def query (ts : Tokens) : Option (Query × Tokens) := do
  let ts ← take [.word "v",.eq,.word "g",.dot] ts
  if let some rest := take [.word "next",.lp,.rp,.semi] ts then return (.next,rest)
  if let some rest := take [.word "throw",.lp] ts then
    let (n,rest) ← numberToken rest
    return (.raise n,← take [.rp,.semi] rest)
  let (n,rest) ← numberToken (← take [.word "return",.lp] ts)
  return (.leave n,← take [.rp,.semi] rest)

def same : List Lexeme := [.word "assert",.dot,.word "sameValue",.lp]
def endCheck : List Lexeme := [.rp,.semi]

def inspection (ts : Tokens) : Option (Action × Tokens) := do
  if let some tail := take [.word "try",.lc] ts then
    let (q,t) ← query tail
    let (n,t) ← numberToken (← take ([.rc,.word "catch",.lp,.word "e",.rp,.lc] ++ same ++
      [.word "e",.comma]) t)
    let t ← take (endCheck ++ [.word "caught",.eq,.word "true",.semi,.rc] ++ same ++
      [.word "caught",.comma,.word "true"] ++ endCheck) t
    return (.inspect q (.failure n),t)
  let (q,t) ← query ts
  let (n,t) ← numberToken (← take (same ++ [.word "v",.dot,.word "value",.comma]) t)
  let (d,t) ← booleanToken (← take (endCheck ++ same ++ [.word "v",.dot,.word "done",.comma]) t)
  return (.inspect q (.result n d),← take endCheck t)

def more : Nat → Tokens → Option Program
  | 0, _ => none
  | _+1, [] => some []
  | fuel+1, ts => do
    let (a,ts) ← opening ts <|> inspection ts
    pure (a :: (← more fuel ts))

def parse (ts : Tokens) : Option Program := do
  let ts ← take [.word "var",.word "f",.comma,.word "g",.comma,.word "v",.semi] ts
  let (first,ts) ← opening ts
  return first :: (← more 64 ts)

end JsProof.Test262.SmFinally
