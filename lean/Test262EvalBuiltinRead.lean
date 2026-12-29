import Test262EvalBuiltinRun
import Test262GlobalPrimitiveRead

/-!
Method names and receiver references, the property helper's fourth argument, the try/catch test, diagnostic expressions, and the loop variable are checked even on branches that do not run. The direct eval payload must pass a separate semantic test.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalBuiltin
open JsProof.Values JsProof.Objects
open GeneratorMeta (V Store World Role fn key num str)

open JsProof.Test262.Runtime (Tokens Lexeme)
open GlobalVisibility (take branch)
open GlobalPrimitive (boolean string numberLit fails cond)

def lex (s : String) : Result Tokens :=
  let input := bytes s
  match GlobalPrimitive.scan (input.length+1) false input with
  | none => reject "eval-builtin" "unsupported token"
  | some ts => .ok ts

def size := [Lexeme.word "eval",.dot,.word "length"]
def invoke (op : String) := [Lexeme.word "eval",.dot,.word op,.lp,.str (GeneratorMeta.ascii "length"),.rp]

def condition (op : List Lexeme) (ts : Tokens) : Option (Bool × Tokens) := do
  let (expected,tail) ← boolean (← cond op ts)
  return (expected,← fails op tail)

def readEnumerable (ts : Tokens) : Option Program := do
  let (attr,tail) ← condition (invoke "propertyIsEnumerable") ts
  let last ← take [.word "var",.word "result",.eq,.word "true",.semi,
    .word "for",.lp,.word "p",.word "in",.word "eval",.rp,.lc,
    .word "if",.lp,.word "p",.same,.str (GeneratorMeta.ascii "length"),.rp,.lc,
    .word "result",.eq,.word "false",.semi,.rc,.rc] tail
  let (answer,end_) ← boolean (← cond [.word "result"] last)
  let [] ← branch end_ | none
  return .enumerable attr answer

def readDelete (ts : Tokens) : Option Program := do
  let (before,tail) ← condition (invoke "hasOwnProperty") ts
  let rest ← take ([.word "delete"] ++ size ++ [.semi]) tail
  let (after,last) ← condition (invoke "hasOwnProperty") rest
  let error ← take ([.word "if",.lp] ++ size ++ [.same,.word "undefined"]) last
  let [] ← branch error | none
  return .deletion before after

def readHelper (ts : Tokens) : Option Program := do
  let first ← take ([.word "var",.word "x",.eq] ++ size ++ [.semi,.word "verifyNotWritable",
    .lp,.word "eval",.comma,.str (GeneratorMeta.ascii "length"),.comma,.word "null",.comma,
    .word "Infinity",.rp,.semi]) ts
  let tail ← take [.word "x"] (← cond size first)
  let [] ← fails size tail | none
  return .readonly

def readArity (ts : Tokens) : Option Program := do
  let (n,tail) ← numberLit (← cond size ts)
  let [] ← fails size tail | none
  return .arity n

def readConstruct (ts : Tokens) : Option Program := do
  let rest ← take [.word "try",.lc,.word "new",.word "eval",.lp,.rp,.semi,.rc,
    .word "catch",.lp,.word "e",.rp,.lc] ts
  let (expected,last) ← boolean (← cond [.lp,.word "e",.word "instanceof",.word "TypeError",.rp] rest)
  let [⟨.rc,_⟩] ← fails [.word "e"] last | none
  return .cannotConstruct expected

def readPrototype (ts : Tokens) : Option Program := do
  let actual : List Lexeme := [.word "eval",.dot,.word "prototype"]
  let tail ← take [.word "undefined"] (← cond actual ts)
  let [] ← fails actual tail | none
  return .absentPrototype

def readPrivate (ts : Tokens) : Option Program := do
  let inside ← take [.word "assert",.dot,.word "throws",.lp,.word "SyntaxError",.comma,
    .word "function",.lp,.rp,.lc,.word "let",.word "o",.eq,.lc,.rc,.semi,
    .word "eval",.lp] ts
  let (src,tail) ← string inside
  let last ← take [.rp,.semi,.rc] tail
  let [] ← GlobalPrimitive.message last | none
  return .invalidPrivate src

def parse : Tokens → Option Program
  | ts@(⟨.word "try",_⟩::_) => readConstruct ts
  | ts@(⟨.word "var",_⟩::_) => readHelper ts
  | ts@(⟨.word "assert",_⟩::_) => readPrivate ts
  | ts => readArity ts <|> readDelete ts <|> readEnumerable ts <|> readPrototype ts

end JsProof.Test262.EvalBuiltin
