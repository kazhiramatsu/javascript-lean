import Test262WeakLife
import Test262PrimitiveConstructGate

/-!
The isConstructor helper applies Reflect.construct with an empty
ordinary target and the probed callable as NewTarget. The direct
construction after the probe is parsed independently. The lexical
block of the negative probe has two distinct fresh declarations.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.WeakConstruct
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (V Store key str flag num unpack repack guarded)
open WeakLife (Brand Operand proto eval)
open KeyedTable (State verifyRead)
open Weak (Action Frame)
open Constructors (Callable Constructible isConstructor reflectConstructGate HelperReturns)

abbrev Tokens := WeakLife.Tokens
def lexAll := WeakLife.lexAll

inductive Program where
  | positive (b : Brand) (expected : Bool) (arg : Operand)
  | negative (expected : Bool) (registry token : String)
  deriving Repr, Lean.ToExpr

namespace Read
open KeyedTable.Read (take datum Reader)
open WeakLife.Read (name brand close operand)

def expected : Reader Bool := fun t => do
  let (.flag b,t) ← datum (← take [.rp,.comma] t) | none
  return (b,← close t)

def positive (b : Brand) (t : Tokens) : Option Program := do
  let (answer,t) ← expected t
  let (target,t) ← brand (← take [.word "new"] t)
  guard (decide (target = b))
  let (arg,t) ← operand (← take [.lp] t)
  let t ← take [.rp] t
  guard (t.isEmpty || (take [.semi] t).any List.isEmpty)
  return .positive b answer arg

def negative (t : Tokens) : Option Program := do
  let (answer,t) ← expected (← take [.dot,.word "prototype",.dot,.word "unregister"] t)
  let (r,t) ← name (← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
    .lp,.rp,.arrow,.lc,.word "let"] t)
  let (token,t) ← name (← take [.eq,.word "new",.word "FinalizationRegistry",.lp,
    .lp,.rp,.arrow,.lc,.rc,.rp,.semi,.word "let"] t)
  guard (r != token)
  let [] ← take [.eq,.lc,.rc,.semi,.word r,.dot,.word "register",.lp,.word token,
    .rp,.semi,.word "new",.word r,.dot,.word "unregister",.lp,.word token,.rp,.semi,.rc,
    .rp,.semi] t | none
  return .negative answer r token

def program (t : Tokens) : Option Program := do
  let (b,t) ← brand (← take [.word "assert",.dot,.word "sameValue",.lp,
      .word "isConstructor",.lp] t)
  if b = .registry then positive b t <|> negative t else positive b t

end Read
def parse := Read.program
end JsProof.Test262.WeakConstruct
