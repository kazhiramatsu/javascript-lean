import Test262TypedDefineSeriesRules
import Test262TypedDefineResizeRead

/-! Complete commands are kept separate from the descriptor helper
definition and from the loop prologue. The helper name is checked
at every invocation, including inside assert.throws callbacks. -/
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

def one : Reader Piece := fun t => do
  if let some t := take [.rc] t then return (.close,t)
  if let some a := helper t then return a
  if let some a := prologue t then return a
  if let some (n,t) := resize t then
    guard (decide (n ≤ 8))
    return (.resize n,t)
  if let some (xs,t) := TypedDefineResize.comparison "taFull" t then return (.observe xs,t)
  definition t

def pieces : Nat → Lex.Tokens → Option (List Piece)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (p,t) ← one t
    return p :: (← pieces n t)

def commands (ctx : Context) : List Piece → Option (List Command)
  | [.close] => some []
  | .resize n :: rest => do return .change n :: (← commands ctx rest)
  | .observe xs :: rest => do return .observe xs :: (← commands ctx rest)
  | .set many x i v response :: rest => do
    guard (decide (many = ctx.many) && (locate ctx.layout x).isSome)
    return .put x i v response :: (← commands ctx rest)
  | _ => none

def grouped : List Piece → Option Program
  | .helper many :: .prologue layout :: rest => do
    let ctx := Context.mk many layout
    let items ← commands ctx rest
    guard (items.any fun c => match c with | .put .. => true | _ => false)
    guard (items.any fun c => match c with | .observe .. => true | _ => false)
    return ⟨ctx,items⟩
  | _ => none

def readPiece (raw : String) : Option Piece := do
  let .ok tokens := lexAll raw | none
  let (p,[]) ← one tokens | none
  return p

def parse (ts : Lex.Tokens) : Option Program := do grouped (← pieces 160 ts)

end JsProof.Test262.TypedDefineSeries
