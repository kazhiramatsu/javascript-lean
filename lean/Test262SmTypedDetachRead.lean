import Test262SmSuperSpreadRead
import Test262SmClassEnvironmentsLex
import Test262TypedChangeInvalidDetach
import Test262TypedColumn

/-!
Consume the whole dense Int32Array input, the helper receiver and the exact callback shape. Validate the single comparison exception. A supplied comparator and nonzero replacement operands fall outside this grammar.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedDetach
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open Assign (lengthKey indexKey)

open FunctionNew (Store deny)

open SmSuperSpread (cls number)
open SmClassEnvironments (throws)
open TypedChangeInvalid (Method)

abbrev lex := SmGeneratorSyntax.lex
abbrev piece := SmGeneratorSyntax.piece
abbrev scheme := SmGeneratorSyntax.scheme

structure Program where
  binding : String
  items : List Nat
  op : Method
  deriving Lean.ToExpr

def items : Nat → Tokens → Option (List Nat × Tokens)
  | 0,_ => none
  | f+1,t => do
    let (x,t) ← number t
    if let some t := take [.comma] t then
      let (xs,t) ← items f t
      return (x::xs,t)
    pure ([x],← take [.rb] t)

def invoked : Tokens → Option (Method × Tokens)
  | ⟨.word "toReversed",_⟩::t => do pure (.reverse,← take [.lp,.rp] t)
  | ⟨.word "toSorted",_⟩::t => do pure (.sort,← take [.lp,.rp] t)
  | ⟨.word "with",_⟩::t => do pure (.replace,← take [.lp,.number 0,.comma,.number 0,.rp] t)
  | _ => none

def parse (ts : Tokens) : Option Program := do
  let (x,t) ← cls (← take [.word "var"] ts)
  guard (x != "Int32Array" && x != "TypeError" && x != "assert")
  let t ← take [.eq,.word "new",.word "Int32Array",.lp,.lb] t
  let (xs,t) ← items 32 t
  let t ← take [.rp,.semi,.word "$DETACHBUFFER",.lp,.word x,.dot,.word "buffer",.rp,.semi] t
  let t ← take [.word x,.dot] (← throws "TypeError" t)
  let (m,t) ← invoked t
  let [] ← finish (← take [.rp] t) | none
  pure ⟨x,xs,m⟩

end JsProof.Test262.SmTypedDetach
