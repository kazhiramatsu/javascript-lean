import Test262TypedViewPlanRead
import Test262TypedFreezeRun

/-! Complete for-of loops over the constructor list provided by
resizableArrayBufferUtils.js. Each loop has a new backing store. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TypedFreeze
open TypedViewPlan
open TypedViewPlan.Read
open KeyedTable.Read (take Reader)

abbrev lexAll := IteratorResize.lexAll

def operation : Reader Op := fun t => do
  if let some (n,t) := resize t then
    guard (decide (n ≤ 8))
    return (.change n,t)
  let (ok,t) ← throwing t
  let (x,t) ← IteratorResize.Read.name (← take [.word "Object",.dot,.word "freeze",.lp] t)
  return (.freeze x ok,← closeThrow (← take [.rp,.semi] t))

def actions (layout : Layout) : Nat → Reader (List Op)
  | 0,_ => none
  | n+1,t => do
    if let some rest := take [.rc] t then return ([],rest)
    let (op,t) ← operation t
    if let .freeze x _ := op then guard (locate layout x).isSome
    let (xs,t) ← actions layout n t
    return (op :: xs,t)

def loops : Nat → Lex.Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (views,t) ← layout t
    let (ops,t) ← actions views 24 t
    guard (ops.any fun op => match op with | .freeze .. => true | _ => false)
    return ⟨views,ops⟩ :: (← loops n t)

def parse (ts : Lex.Tokens) : Option Program := do
  guard (!ts.isEmpty)
  loops 8 ts

end JsProof.Test262.TypedFreeze
