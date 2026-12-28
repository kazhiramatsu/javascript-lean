import Test262ResourceBuiltin

/-! A detached built-in is reached through its original function
identity or the get field on a materialized descriptor. Ordinary
properties that look like internal slots remain ordinary properties. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.ResourceBrand
open Objects ResourceStack ResourceBuiltin
open GeneratorMeta (V key ascii num flag str)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := ResourceStack.lexAll

inductive Receiver where
  | datum (x : Scalar)
  | fake (name : Values.Text)
  | array | holder | ctor
  | ref (name : String)
  deriving Repr, Lean.ToExpr

inductive Op where
  | newSymbol
  | create (destination : String) (k : Family) (arg : Bool)
  | normal (x : Receiver)
  | denied (x : Receiver)
  deriving Repr, Lean.ToExpr

def Op.binding : Op → Option String
  | .create x .. => some x
  | .newSymbol => some "s"
  | _ => none

def alias (k : Family) (m : Member) :=
  if m = .field then "descriptor" else m.name k

structure Program where
  k : Family
  m : Member
  body : List Op
  deriving Repr, Lean.ToExpr

namespace Parse
open ProtoRealm.Read (take word)
open ProxyCall.Read (assertionEnd)
open JsProof.Test262.Runtime (Lexeme)

def member (k : Family) (name : String) : Option Member :=
  [Member.adopt,.defer,.dispose,.move,.use].find? (fun m => m.name k == name)

def init (ts : Tokens) : Option ((Family × Member) × Tokens) := do
  if let some t := take [.word "var",.word "descriptor",.eq,.word "Object",.dot,
      .word "getOwnPropertyDescriptor",.lp] ts then
    let (name,t) ← word t
    let k ← familyOf name
    let t ← take [.dot,.word "prototype",.comma,.str (ascii "disposed"),.rp,.semi] t
    return ((k,.field),t)
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "typeof"] ts
  let (name,t) ← word t
  let k ← familyOf name
  let (field,t) ← word (← take [.dot,.word "prototype",.dot] t)
  let m ← member k field
  let t ← assertionEnd (← take [.comma,.str (ascii "function")] t)
  let t ← take [.word "var",.word field,.eq,.word name,.dot,.word "prototype",.dot,
    .word field,.semi] t
  return ((k,m),t)

def receiver (k : Family) (ts : Tokens) : Option (Receiver × Tokens) := do
  if let some t := take [.word k.name,.dot,.word "prototype"] ts then return (.holder,t)
  if let some t := take [.word k.name] ts then return (.ctor,t)
  if let some t := take [.lb,.rb] ts then return (.array,t)
  if let some t := take [.lc,.lb] ts then
    let ⟨.str name,_⟩ :: t := t | none
    return (.fake name,← take [.rb,.colon,.lc,.rc,.rc] t)
  if let some (name,t) := word ts then
    if ["s","stack","asyncStack"].contains name then return (.ref name,t)
  let (a,t) ← ResourceStack.Read.scalar ts
  match a with
  | .literal _ | .symbol => return (.datum a,t)
  | _ => none

def target (k : Family) (m : Member) : List Lexeme :=
  if m = .field then [.word "descriptor",.dot,.word "get"] else [.word (m.name k)]

def application (k : Family) (m : Member) (ts : Tokens) : Option (Receiver × Tokens) := do
  let t ← take (target k m ++ [.dot,.word "call",.lp]) ts
  let (x,t) ← receiver k t
  return (x,← take [.rp,.semi] t)

def op (k : Family) (m : Member) (async : Bool) (ts : Tokens) : Option (Op × Tokens) := do
  if let some t := take [.word "var",.word "s",.eq,.word "Symbol",.lp,.rp,.semi] ts then
    return (.newSymbol,t)
  if let some t := take [.word "var"] ts then
    let (dest,t) ← word t
    guard (dest = "stack" ∨ dest = "asyncStack")
    let (name,t) ← word (← take [.eq,.word "new"] t)
    let c ← familyOf name
    let t ← take [.lp] t
    let a := take [.word "function",.lp,.rp,.lc,.rc] t
    return (.create dest c a.isSome,← take [.rp,.semi] (a.getD t))
  if !async && m == .field then
    if let some (x,t) := application k m ts then return (.normal x,t)
  let head := if async then [.word "await",.word "assert",.dot,.word "throwsAsync"]
    else [.word "assert",.dot,.word "throws"]
  let t ← take (head ++ [.lp,.word "TypeError",.comma,.word "function",.lp,.rp,.lc]) ts
  let t ← if async then take [.word "return"] t else some t
  if async then ProxyOrigin.Read.sameLine t
  let (x,t) ← application k m t
  return (.denied x,← assertionEnd (← take [.rc] t))

def ops (k : Family) (m : Member) (async : Bool) : Nat → Tokens → Option (List Op)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (x,t) ← op k m async ts
    return x :: (← ops k m async n t)
end Parse

def parse (ts : Tokens) : Option Program := do
  let ((k,m),t) ← Parse.init ts
  guard (¬(k = .async ∧ m = .dispose))
  let body ← Parse.ops k m false t.length t
  guard (body.any fun op => match op with | .denied _ => true | _ => false)
  return ⟨k,m,body⟩

end JsProof.Test262.ResourceBrand
