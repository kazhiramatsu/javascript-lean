import Test262StringPaddingLoopRead

/-! Consume the two nullish calls, Proxy construction, direct calls,
counted loop and final descriptor observations. The source resolves
each use of the handler parameter, filler, accumulator and index. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
namespace JsProof.Test262.StringPaddingLoop
open Objects
open Objects.Strings.Build
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open Values (Datum Text Number)

structure Loop where
  filler : Text
  body : Text
  base : Nat
  count : Nat
  deriving Repr, Lean.ToExpr

structure Plan where
  start : Borrow
  finish : Borrow
  proxy : Proxy
  direct : List Direct
  loop : Loop
  startArity : Nat
  endArity : Nat
  deriving Repr, Lean.ToExpr

abbrev Program := List Item

def header : Program → Option (Borrow × Borrow × Program)
  | .badThis x :: .attempt :: .borrowed a left :: .endCall ::
    .attempt :: .borrowed b right :: .endCall :: .endBlock :: tail => do
    guard (Realm.scriptIdentifier x && x == a && x == b)
    guard (left.side = .start ∧ right.side = .finish)
    return (left,right,tail)
  | _ => none

def trap : Program → Option (String × Proxy × Program)
  | .proxy p :: .get obj field :: .absent a b :: .arrow c n :: .raises s ::
    .endBlock :: .endCall :: .use other call want :: rest => do
    guard (Realm.scriptIdentifier p && Realm.scriptIdentifier obj &&
      Realm.scriptIdentifier field && obj != field)
    guard (p = other ∧ a = field ∧ b = field ∧ c = field)
    return (p,⟨⟨n,s⟩,call,want⟩,rest)
  | _ => none

def directCalls : Program → List Direct × Program
  | .direct d :: ts
  | .attempt :: .reject d :: .endCall :: ts =>
    let (ds,rest) := directCalls ts
    (d::ds,rest)
  | ts => ([],ts)

def tail (proxyName : String) : Program → Option (Loop × Nat × Nat)
  | [.assign f fill,.assign a [],.loop i j n,.append aa ff ix again,
      .preview .start a1 s1 n1 i1 f1,.preview .finish a2 s2 n2 i2 f2,
      .endBlock,.arity .start startArity,.arity .finish endArity] => do
    guard (Realm.scriptIdentifier f && Realm.scriptIdentifier a && Realm.scriptIdentifier i)
    guard (f ≠ a ∧ f ≠ i ∧ a ≠ i ∧ f ≠ proxyName ∧ a ≠ proxyName)
    guard (a = aa ∧ f = ff ∧ i = ix ∧ f = again ∧ i = j)
    guard (a = a1 ∧ a = a2 ∧ i = i1 ∧ i = i2 ∧ f = f1 ∧ f = f2)
    guard (s1 = s2 ∧ n1 = n2)
    return (⟨fill,s1,n1,n⟩,startArity,endArity)
  | _ => none

def organize (items : Program) : Option Plan := do
  let rows := items.filter fun i => match i with | Item.trivia => false | _ => true
  let (left,right,ts) ← header rows
  let (p,proxy,ts) ← trap ts
  let (direct,ts) := directCalls ts
  let (loop,a,b) ← tail p ts
  return ⟨left,right,proxy,direct,loop,a,b⟩

end JsProof.Test262.StringPaddingLoop
