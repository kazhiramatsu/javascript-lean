import Test262RegExpLiveCursorReader

/-! Read every statement after the non-empty loop, with no trailing tokens.
The line-sensitive lexer check also rejects a line after return. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpLiveCursor
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpRecompile (Machine Parsed runtime)
open RegExpTemplate (text)
open StringMatchIterator (builtinExec)

abbrev lexAll := RegExpArrowScan.lexAll

def flagsList : Nat → Reader (List Text)
  | _ , .text f :: .rb :: .rp :: .lc :: ts => do
    guard (outer f)
    return ([f],ts)
  | n+1, .text f :: .comma :: ts => do
    guard (outer f)
    let (fs,tail) ← flagsList n ts
    return (f::fs,tail)
  | _,_ => none

def trailing (name : String) : Nat → Tokens → Option (List (Text × Row))
  | _, [] => some []
  | n+1, ts => do
    let (r,rest) ← direct name ts
    return r :: (← trailing name n rest)
  | 0, _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts)
  let .word "for" :: .lp :: .word "var" :: .word flag :: .word "of" :: .lb :: tail :=
    ts.map Lex.Token.kind | none
  guard (safe [] flag)
  let (fs,rest) ← flagsList 5 tail
  let ((names,r),more) ← repeated flag rest
  return ⟨names,fs,r,← trailing names.receiver 8 more⟩

end JsProof.Test262.RegExpLiveCursor
