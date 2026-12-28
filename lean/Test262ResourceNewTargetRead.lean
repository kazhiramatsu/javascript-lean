import Test262ResourceConstructRun
import ObjectDefineOwn

/-! Extract the constructor, the realm of the replacement constructor,
all prototype mutations and independently stated expectations. No custom
function body is executed without a matching transition. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 3800000
namespace JsProof.Test262.ResourceNewTarget
open Objects ResourceStack
open GeneratorMeta (V key ascii num flag str)
open ResourcePromise (World)

abbrev Tokens := Runtime.Tokens
abbrev lexAll := ResourceStack.lexAll

inductive Expected where
  | object | array | here | away
  deriving Repr, Lean.ToExpr

structure Edit where
  value : ResourceStack.Scalar
  want : Expected
  deriving Repr, Lean.ToExpr

inductive Action where
  | edits (remote : Bool) (edits : List Edit)
  | custom (first second : Expected)
  | abrupt (calls : Nat)
  | derived (base sub : Bool)
  deriving Repr, Lean.ToExpr

structure Program where
  k : Family
  action : Action
  deriving Repr, Lean.ToExpr

def Program.foreign (p : Program) : Bool :=
  match p.action with | .edits remote _ => remote | _ => false

namespace Parse
open JsProof.Test262.Runtime (Lexeme)
open ProtoRealm.Read (take word)
open ProxyCall.Read (assertionEnd)
open ProxyOrigin.Read (sameLine)

def stack : List Lexeme := [.word "var",.word "stack",.semi]

def reflectCall (k : Family) (target : String) : List Lexeme :=
  [.word "Reflect",.dot,.word "construct",.lp,.word k.name,.comma,.lb,.rb,.comma,
    .word target,.rp,.semi]

def assertProto (k : Family) (target : String) (ts : Tokens) : Option (Expected × Tokens) := do
  let t ← take ([.word "stack",.eq] ++ reflectCall k target ++ ResourceConstruct.Parse.same ++
    [.word "Object",.dot,.word "getPrototypeOf",.lp,.word "stack",.rp,.comma]) ts
  let remote := take [.word "other",.dot] t
  let (name,t) ← word (remote.getD t)
  let want ← if name = k.name then some (if remote.isSome then Expected.away else .here)
    else if remote.isSome then none else if name = "Array" then some .array
    else if name = "Object" then some .object else none
  return (want,← assertionEnd (← take [.dot,.word "prototype"] t))

def edits (k : Family) : Nat → Tokens → Option (List Edit)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (v,t) ← Read.scalar (← take [.word "newTarget",.dot,.word "prototype",.eq] ts)
    match v with
    | .literal _ | .symbol => pure ()
    | _ => none
    let (p,t) ← assertProto k "newTarget" (← take [.semi] t)
    return ⟨v,p⟩ :: (← edits k n t)

def repeated (k : Family) (ts : Tokens) : Option Action := do
  let foreignCtor := take [.word "var",.word "other",.eq,.word "$262",.dot,.word "createRealm",
    .lp,.rp,.dot,.word "global",.semi,.word "var",.word "newTarget",.eq,.word "new",
    .word "other",.dot,.word "Function",.lp,.rp,.semi] ts
  let t ← take stack (foreignCtor.getD ts)
  let t ← if foreignCtor.isSome then some t else
    take [.word "function",.word "newTarget",.lp,.rp,.lc,.rc] t
  let xs ← edits k t.length t
  guard (!xs.isEmpty)
  return .edits foreignCtor.isSome xs

def bound : List Lexeme := [.word "var",.word "newTarget",.eq,.word "function",.lp,.rp,.lc,.rc,
    .dot,.word "bind",.lp,.word "null",.rp,.semi,.word "Object",.dot,.word "defineProperty",
    .lp,.word "newTarget",.comma,.str (ascii "prototype"),.comma,.lc,.word "get",.colon,
    .word "function",.lp,.rp,.lc]

def closeGet : List Lexeme := [.rc,.rc,.rp,.semi]

def custom (k : Family) (ts : Tokens) : Option Action := do
  let (p,t) ← assertProto k "Object" (← take stack ts)
  let t ← take (bound ++ [.word "return"]) t
  sameLine t
  let (q,t) ← assertProto k "newTarget" (← take ([.word "Array",.dot,.word "prototype",.semi] ++ closeGet) t)
  guard t.isEmpty
  return .custom p q

def abrupt (k : Family) (ts : Tokens) : Option Action := do
  let t ← take ([.word "var",.word "calls",.eq,.number 0,.semi] ++ bound ++
    [.word "calls",.addEq,.number 1,.semi,.word "throw"]) ts
  sameLine t
  let t ← take ([.word "new",.word "Test262Error",.lp,.rp,.semi] ++ closeGet ++
    [.word "assert",.dot,.word "throws",.lp,.word "Test262Error",.comma,.word "function",.lp,
     .rp,.lc] ++ reflectCall k "newTarget" ++ [.rc]) t
  let t ← assertionEnd t
  let ⟨.number n,_⟩ :: t ← take (ResourceConstruct.Parse.same ++ [.word "calls",.comma]) t | none
  guard (← assertionEnd t).isEmpty
  return .abrupt n

def instanceTest (name : String) (ts : Tokens) : Option (Bool × Tokens) := do
  let t ← take [.word "assert",.lp] ts
  let neg := take [.bang,.lp] t
  let t ← take [.word "stack2",.word "instanceof",.word name] (neg.getD t)
  return (neg.isNone,← assertionEnd (← take (if neg.isSome then [.rp] else []) t))

def derived (k : Family) (ts : Tokens) : Option Action := do
  let name := "My" ++ k.name
  let t ← take [.word "class",.word name,.word "extends",.word k.name,.lc,.rc,
    .word "var",.word "stack1",.eq,.word "new",.word name,.lp,.rp,.semi,
    .word "var",.word "stack2",.eq,.word "stack1",.dot,.word "move",.lp,.rp,.semi] ts
  let (a,t) ← instanceTest k.name t
  let (b,t) ← instanceTest name t
  guard t.isEmpty
  return .derived a b

def forKind (k : Family) (ts : Tokens) : Option Program := do
  let act ← repeated k ts <|> custom k ts <|> abrupt k ts <|> derived k ts
  return ⟨k,act⟩

end Parse

def parse (ts : Tokens) := Parse.forKind .sync ts <|> Parse.forKind .async ts

end JsProof.Test262.ResourceNewTarget
