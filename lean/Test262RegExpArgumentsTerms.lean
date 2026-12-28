import Test262RegExpArgumentsRun

/-! An ordinary callback assigns either arguments or this to its
captured variable. The source receiver in every invocation is tied to
the original literal or to the variable where exec was installed. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.RegExpArguments.Parser
open TypedArrayBrands (Reader Tokens)
open RegExpWord.Parser (fresh)
open RegExpCallback.Parser (call fixed Binding)
open BigIntMethod.Parser (blockEnd)
open Values (Text Datum)

structure Names where
  output : String
  init : Datum
  fn : String

def initial : Reader Datum
  | .semi :: xs => some (.undef,xs)
  | .gt :: ts => do
    let (d,.semi :: xs) ← BoxedMethod.Parser.literal ts | none
    return (d,xs)
  | _ => none

def before (rhs : String) : Reader Names
  | .word "var" :: .word out :: ts => do
    guard (fresh fixed out)
    let (d,.word "var" :: .word fn :: .gt :: .word "function" :: .lp :: .rp ::
      .lc :: .word lhs :: .gt :: .word expr :: more) ← initial ts | none
    guard (fresh (out :: fixed) fn ∧ out = lhs ∧ expr = rhs)
    let .semi :: tail ← blockEnd more | none
    return (⟨out,d,fn⟩,tail)
  | _ => none

def matcher (n : Names) : Reader (Option Binding)
  | .word "var" :: .word rx :: .gt :: .word lit :: .semi ::
      .word base :: .dot :: .word "exec" :: .gt :: .word "function" :: .lp :: .rp ::
      .lc :: .word "return" :: .lb :: .rb :: xs => do
    guard (fresh (n.output :: n.fn :: fixed) rx ∧ rx = base)
    let pat ← RegExpSyntax.literal lit
    guard (!pat.flags.contains 103)
    let .semi :: tail ← blockEnd xs | none
    return (some (rx,.inline pat),tail)
  | xs => some (none,xs)

def inlineCall (n : Names) (ts : Tokens) :
    Option ((RegExpSyntax.Literal × Text) × Tokens) := do
  let ((.inline pat,s),.semi :: rest) ← call none n.fn ts | none
  return ((pat,s),rest)

end JsProof.Test262.RegExpArguments.Parser
