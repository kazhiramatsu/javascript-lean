import Test262TypedDefineSeriesSyntax
import Test262TypedDefineResizeRead

/-! Complete commands are kept separate from the descriptor helper
definition and from the loop prologue. The helper name is checked
at every invocation, including inside assert.throws callbacks. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.TypedDefineSeries
open TypedViewPlan
open TypedViewPlan.Read
open KeyedTable.Read (Reader take word)
open IteratorResize.Read (name nat)

abbrev lexAll := IteratorResize.lexAll

inductive Piece where
  | helper (many : Bool)
  | prologue (layout : Layout)
  | set (many : Bool) (x : Slot) (index value : Nat) (expected : Response)
  | observe (values : List Nat)
  | resize (n : Nat)
  | close
  deriving Repr, Lean.ToExpr

def callee : Reader Bool := fun t => do
  let (label,t) ← word t
  match label with
  | "DefinePropertyMayNeedBigInt" => return (false,t)
  | "DefinePropertiesMayNeedBigInt" => return (true,t)
  | _ => none

def descriptor (ts : Lex.Tokens) := take [.lc,.word "value",.colon,.word "MayNeedBigInt",.lp,
  .word "ta",.comma,.word "value",.rp,.rc] ts

def helper : Reader Piece := fun t => do
  let (many,t) ← callee (← take [.word "function"] t)
  let t ← take [.lp,.word "ta",.comma,.word "index",.comma,.word "value",.rp,.lc] t
  if many then
    let t ← take [.word "const",.word "values",.eq,.lc,.rc,.semi,
      .word "values",.lb,.word "index",.rb,.eq] t
    let t ← take [.semi,.word "Object",.dot,.word "defineProperties",.lp,.word "ta",.comma,
      .word "values",.rp,.semi,.rc] (← descriptor t)
    return (.helper true,t)
  let t ← take [.word "Object",.dot,.word "defineProperty",.lp,.word "ta",.comma,
    .word "index",.comma] t
  return (.helper false,← take [.rp,.semi,.rc] (← descriptor t))

def prologue : Reader Piece := fun t => do
  let (views,t) ← layout t
  let t ← take [.word "const",.word "taFull",.eq,.word "new",.word "ctor",.lp,.word "rab",
    .comma,.decimal 0,.rp,.semi] t
  return (.prologue views,t)

def definition : Reader Piece := fun t => do
  let (status,t) := match throwing t with
    | some (true,ts) => (Response.typeError,ts)
    | some (false,ts) => (.rangeError,ts)
    | none => (.normal,t)
  let (many,t) ← callee t
  let (x,t) ← name (← take [.lp] t)
  let (i,t) ← nat (← take [.comma] t)
  let (v,t) ← nat (← take [.comma] t)
  guard (decide (i < 10) && decide (v < 21))
  let t ← take [.rp,.semi] t
  let t ← if status = .normal then some t else closeThrow t
  return (.set many x i v status,t)
end JsProof.Test262.TypedDefineSeries
