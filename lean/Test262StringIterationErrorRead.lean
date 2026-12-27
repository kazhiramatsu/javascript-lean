import Test262StringIterationErrorRun
import Test262ProtocolPropertyRead

/-! Closed object literals with ordered conversion methods. The only
permitted outer write is a postfix increment of an optional fresh
zero counter. A declared counter requires an observation after catch. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.StringIterationError
abbrev lexAll := StringCreationScan.lexAll

namespace Parser
open TypedArrayBrands (Reader Tokens)
open StringScripts.Parser (Scope fields)
open BoxedMethod.Parser (literal)
open BigIntMethod.Parser (close blockEnd)

def counter : Reader (Scope × Option String)
  | .word "var" :: .word name :: .gt :: .decimal 0 :: .semi :: xs => do
    guard (Realm.scriptIdentifier name)
    return ((({} : Scope).bind name true,some name),xs)
  | ts => some (({},none),ts)

def assertion (name : String) : Reader Bool
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word error :: .comma ::
      .word "function" :: .lp :: .rp :: .lc :: xs => do
    guard (error = "TypeError" ∨ error = "Test262Error")
    let (.iterator,.dot :: .word "call" :: .lp :: .word arg :: .rp :: tail) ←
      ProtocolSymbols.member xs | none
    guard (arg = name)
    return (decide (error = "Test262Error"),← close none (← blockEnd tail))
  | _ => none

def observe : Option String → Tokens → Option (Option (String × Values.Datum))
  | none,[] => some none
  | some id,.word "assert" :: .dot :: .word "sameValue" :: .lp ::
      .word name :: .comma :: xs => do
    guard (name = id)
    let (d,rest) ← literal xs
    let [] ← close none rest | none
    return some (name,d)
  | _,_ => none

def read (ts : Tokens) : Option Program := do
  let ((env,n),.word "var" :: .word name :: .gt :: .lc :: xs) ← counter ts | none
  guard (env.safe name)
  let (entries,.semi :: rest) ← fields env [] 4 xs | none
  let (harness,tail) ← assertion name rest
  return ⟨← observe n tail,name,entries,harness⟩

end Parser

def parse (ts : Lex.Tokens) := Parser.read (ts.map Lex.Token.kind)

end JsProof.Test262.StringIterationError
