import Test262RegExpMatchSnapshotRun
import Test262RegExpMatchIteratorRead
import Test262RegExpExecArgumentsTerms

/-! Iterator creation and validation share a binding witness. Capturing
the argument list is a separate statement from incrementing the count.
The two identifiers and every script binding must be distinct. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpMatchSnapshot.Parser
open TypedArrayBrands (Reader Tokens)
open RegExpMatchIterator.Parser (subject receiver)
open RegExpWord.Parser (fresh expected start)
open RegExpMatch (Literal)
open BigIntMethod.Parser (blockEnd close)
open BoxedMethod.Parser (literal)
open StringIteration.Parser (assertion)
open RegExpExecArguments (Slots)
open Values (Text)

structure Binding where
  source : RegExpWord.Parser.Bindings
  iter : String

def binding (used : List String) (r : String) (ts : Tokens) : Option (Binding × Tokens) := do
  let ((name,s),.word "var" :: .word it :: .gt :: xs) ← subject (r :: used) ts | none
  guard (fresh (name :: r :: used) it)
  let b : RegExpWord.Parser.Bindings := ⟨r,false,name,s⟩
  let .semi :: rest ← start b xs | none
  return (⟨b,it⟩,rest)

def finish (p : Literal) (b : Binding) (a : Action) (ts : Tokens) : Option Program := do
  let .word it :: tail ← RegExpWord.Parser.compare ts | none
  guard (it = b.iter)
  let (tests,[]) ← expected b.source tail | none
  return ⟨p,a,b.source.subject,tests⟩

def callback (n : Slots) (r : String) : Reader Body
  | .word obj :: .dot :: .word "constructor" :: .gt :: .lc :: .lb :: .word "Symbol" ::
      .dot :: .word "species" :: .rb :: .colon :: .word "function" :: .lp :: .rp ::
      .lc :: .word count :: .question :: .semi :: .word args :: .gt :: .word "arguments" ::
      .semi :: .word "return" :: .word pattern :: xs => do
    guard (r = obj ∧ count = n.count ∧ args = n.args)
    let .rc :: .semi :: rest ← blockEnd xs | none
    return (⟨n,← Literal.read pattern⟩,rest)
  | _ => none

def index (args : String) (n : Nat) : Tokens → Option Tokens
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word obj ::
      .lb :: .decimal i :: .rb :: .comma :: xs => do
    guard (args = obj ∧ i = n)
    return xs
  | _ => none

def observations (n : Slots) (r : String) : Reader Checks
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word count :: .comma :: ts => do
    guard (n.count = count)
    let (calls,tail) ← literal ts
    let (len,tail) ← literal (← assertion n.args "length" (← close none tail))
    let .word name :: tail ← index n.args 0 (← close none tail) | none
    guard (name = r)
    let .text flags :: tail ← index n.args 1 (← close none tail) | none
    return (⟨calls,len,flags⟩,← close none tail)
  | _ => none

end JsProof.Test262.RegExpMatchSnapshot.Parser
