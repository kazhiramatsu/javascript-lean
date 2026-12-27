import Test262RegExpExecArgumentsRun
import Test262RegExpExecReuseRead

/-! Distinct global bindings, a single helper parameter, a fresh
zero-formal closure per invocation and a line-aware assignment boundary.
The only postfix increment is in the body that captured arguments. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpExecArguments.Parser
open RegExpActions
open TypedArrayBrands (Reader Tokens)
open RegExpWord.Parser (fresh)
open BigIntMethod.Parser (blockEnd)

structure Names where
  input : Input
  used : List String
  subject : String
  it : String
  slots : Slots
  helper : String
  param : String

def before : Reader Names
  | .word "var" :: .word re :: .gt :: .word "/./g" :: .semi ::
      .word "var" :: .word str :: .gt :: .text text :: .semi ::
      .word "var" :: .word it :: .gt :: .word base :: .lb :: .word "Symbol" ::
      .dot :: .word "matchAll" :: .rb :: .lp :: .word arg :: .rp :: .semi ::
      .word "var" :: .word args :: .comma :: .word count :: .semi ::
      .word "function" :: .word helper :: .lp :: .word param :: .rp :: .lc :: xs => do
    guard (base = re ∧ arg = str)
    guard (fresh [] re ∧ fresh [re] str ∧ fresh [re,str] it)
    guard (fresh [re,str,it] args ∧ fresh [re,str,it,args] count)
    let used := [re,str,it,args,count]
    guard (fresh used helper ∧ fresh (helper :: used) param)
    return (⟨⟨text,true⟩,param :: helper :: used,str,it,⟨args,count⟩,helper,param⟩,xs)
  | _ => none

def closure (n : Names) : Tokens → Option Tokens
  | .word args :: .gt :: .word "arguments" :: .semi :: .word count :: .question ::
      .semi :: .word "return" :: .word param :: xs => do
    guard (args = n.slots.args ∧ count = n.slots.count ∧ param = n.param)
    let .semi :: .word "return" :: .word it :: .dot :: .word "next" :: .lp :: .rp :: tail
      ← blockEnd xs | none
    guard (it = n.it)
    blockEnd tail
  | _ => none

def helper (n : Names) : Tokens → Option Tokens
  | .word args :: .gt :: .word "undefined" :: .semi :: .word count :: .gt ::
      .decimal 0 :: .semi :: .word "RegExp" :: .dot :: .word "prototype" ::
      .dot :: .word "exec" :: .gt :: .word "function" :: .lp :: .rp :: .lc :: xs => do
    guard (args = n.slots.args ∧ count = n.slots.count)
    closure n xs
  | _ => none

def permitted (t : Lex.Token) := match t.kind with
  | .question => !t.line
  | _ => true

def kinds (brace : Bool) : Lex.Tokens → Tokens
  | [] => []
  | t :: ts =>
    let closed := match t.kind with | .rc => true | _ => false
    let tail := kinds closed ts
    match t.kind with
    | .word "return" =>
      if brace && t.line then .semi :: t.kind :: tail else t.kind :: tail
    | _ => t.kind :: tail

end JsProof.Test262.RegExpExecArguments.Parser
