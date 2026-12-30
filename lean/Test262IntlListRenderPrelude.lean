import Test262IntlListRenderLex

/-!
The custom iterator has a fixed operand order. Check both sides of the no-LineTerminator-here restrictions, including arrow heads and the postfix increment. The two prototype assignments require actual ASI boundaries or explicit semicolons.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlListRender
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open PromiseMethod (take)
open Intl.Options (ascii)
open IntlConstruction.Read (assertion)

namespace Read
def lit (s : String) : Lexeme := .str (ascii s)
def asi : Tokens → Option Tokens
  | ⟨.semi,_⟩::tail => some tail
  | ⟨k,true⟩::tail => some (⟨k,true⟩::tail)
  | _ => none

def attached (k : Lexeme) : Tokens → Option Tokens
  | ⟨x,false⟩::tail => if x = k then some tail else none
  | _ => none

def custom : Lexeme := .word "CustomIterator"
def checkParts : Lexeme := .word "verifyFormatParts"
def member (k : String) := [Lexeme.word "this",.dot,.word k]
def symbol := [Lexeme.lb,.word "Symbol",.dot,.word "iterator",.rb]
def writeProto := [custom,.dot,.word "prototype"]
def call := [Lexeme.eq,.word "function",.lp,.rp,.lc]
def head := [Lexeme.word "function",custom,.lp,.word "array",.rp,.lc]
def fields := member "i" ++ [.eq,.number 0,.semi] ++ member "array" ++ [.eq,.word "array",.semi,.rc]
def iterator := writeProto ++ symbol ++ call ++ [.word "return"]
def branch := member "i" ++ [.word ">="] ++ member "array" ++ [.dot,.word "length",.rp,.lc,.word "return"]
def onDone := [lit "done",.colon,.word "true",.comma,.rc,.semi,.rc,.word "return"]
def lookup := [lit "value",.colon] ++ member "array" ++ [.lb] ++ member "i"
def yielded := [Lexeme.rb,.comma,lit "done",.colon,.word "false",.comma,.rc,.semi,.rc]

def iteration (ts : Tokens) : Option Tokens := do
  let t ← take (head ++ fields ++ iterator) ts
  let t ← asi (← take [.semi,.rc] (← attached (.word "this") t))
  let t ← take (writeProto ++ [.dot,.word "next"] ++ call ++ [.word "if",.lp] ++ branch) t
  let t ← take onDone (← attached .lc t)
  let t ← take lookup (← attached .lc t)
  asi (← take yielded (← attached .increment t))

def a := Lexeme.word "a"
def transforms (ts : Tokens) : Option Tokens := do
  let t ← take [.word "const",.word "transforms",.eq,.lb,a] ts
  let t ← take [a,.comma,a] (← attached .arrow t)
  let t ← take (a::symbol ++ [.lp,.rp,.comma,a]) (← attached .arrow t)
  take [.word "new",custom,.lp,a,.rp,.comma,.rb,.semi] (← attached .arrow t)

def parameters := [Lexeme.word "function",checkParts,.lp,.word "actual",.comma,
  .word "expected",.comma,.word "message",.rp,.lc]
def index (k : String) : List Lexeme :=
  if k = "length" then [] else [.lb,.word "i",.rb]
def field (side k : String) := [Lexeme.word side] ++ index k ++ [.dot,.word k]
def equals (k : String) := assertion ++ field "actual" k ++ [.comma] ++
  field "expected" k ++ [.comma,.word ("template:" ++ k),.rp,.semi]
def loopStart := [Lexeme.word "for",.lp,.word "let",.word "i",.eq,.number 0,.semi,.word "i",.word "<"]
def loop := loopStart ++ field "actual" "length" ++ [.semi,.increment,.word "i",.rp,.lc]

def prelude (ts : Tokens) : Option (Method × Tokens) := do
  let (method,t) ← if let some t := take parameters ts then do
      let t ← take (equals "length" ++ loop ++ equals "type" ++ equals "value" ++ [.rc,.rc]) t
      pure (Method.parts,t)
    else pure (Method.format,ts)
  return (method,← transforms (← iteration t))
end Read
end JsProof.Test262.IntlListRender
