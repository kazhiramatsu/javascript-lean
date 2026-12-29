import Test262TypedDefineResizeRun
import Test262TypedViewPlanRead

/-! Read the constructor, optional prior resize, effectful toString,
MayNeedBigInt receiver, and assertion independently. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TypedDefineResize
open TypedViewPlan
open TypedViewPlan.Read
open KeyedTable.Read (take Reader)
open IteratorResize.Read (nat)

abbrev lexAll := IteratorResize.lexAll

def items : Nat → Reader (List Nat)
  | 0,_ => none
  | n+1,t => do
    if let some t := take [.rb] t then return ([],t)
    let (v,t) ← nat t
    if let some t := take [.rb] t then return ([v],t)
    let (xs,t) ← items n (← take [.comma] t)
    return (v :: xs,t)

def comparison (view : String) : Reader (List Nat) := fun t => do
  let t ← take [.word "assert",.dot,.word "compareArray",.lp,.word "ToNumbers",.lp,
    .word view,.rp,.comma,.lb] t
  let (xs,t) ← items 9 t
  return (xs,← take [.rp,.semi] t)

def scenario : Reader Case := fun ts => do
  let ([site],t) ← layout ts | none
  let (prior,t) := match resize t with
    | some (n,rest) => (some n,rest)
    | none => (none,t)
  let t ← arrow (← take [.word "const",.word "evil",.eq,.lc,.word "toString",.colon] t)
  let (n,t) ← resize t
  let t ← take [.word "return"] t
  sameLine t
  let (i,t) ← nat t
  let t ← take [.semi,.rc,.rc,.semi] t
  let (expect,t) := match throwing t with
    | some (typeError,more) => (some typeError,more)
    | none => (none,t)
  let x := site.name.text
  let t ← take [.word "Object",.dot,.word "defineProperty",.lp,.word x,.comma,
    .word "evil",.comma,.lc,.word "value",.colon,.word "MayNeedBigInt",.lp,.word x,.comma] t
  let (v,t) ← nat t
  let t ← take [.rp,.rc,.rp,.semi] t
  guard (decide (n ≤ 8) && decide (prior.getD 0 ≤ 8) && decide (i < 10) && decide (v < 21))
  if let some typeError := expect then
    return (⟨site,prior,n,i,v,.raises typeError⟩,← take [.rc] (← closeThrow t))
  let (xs,t) ← comparison x t
  return (⟨site,prior,n,i,v,.returns xs⟩,← take [.rc] t)

def loops : Nat → Lex.Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (p,t) ← scenario t
    return p :: (← loops n t)

def parse (ts : Lex.Tokens) : Option Program := do
  guard (!ts.isEmpty)
  loops 8 ts

end JsProof.Test262.TypedDefineResize
