import ObjectAssignmentSuper
import Test262CompoundAccess

/-!
Simple computed assignments with throwing expressions, nested updates,
and a counted property-key conversion. SuperProperty is confined to a
class method with an empty derived constructor or a static method.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentProperty
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open Objects.Compound.Property (Hooks Expression Raw)
open CompoundAccess (Base Expected KeyExpression ErrorKind constant matchError Matches)
open Objects.Assignment (Actions Executes)

abbrev Tokens := Compound.Tokens
abbrev lexAll := Compound.lexAll

structure Trial where
  expected : Expected
  base : Option Base
  property : KeyExpression
  rhs : ErrorKind
  deriving Repr, Lean.ToExpr

inductive Target where
  | member (base : Base)
  | staticMethod (property : V)
  deriving Repr, Lean.ToExpr

structure Count where
  initial : Nat
  target : Target
  amount : Nat
  expected : V
  deriving Repr, Lean.ToExpr

inductive Program where
  | errors (first second : Trial)
  | checkedKey (name : Text) (v : V)
  | count (trial : Count)
  deriving Repr, Lean.ToExpr

namespace Read
open ProtoRealm.Read (take word Reader)
open ProxyOrigin.Read (sameLine stringKey)
open ObjectBox.Read (literal assertionEnd endStatement)
open CompoundAccess.Read (message closure nat)
open JsProof.Test262.Runtime (Lexeme)

def baseValue : Reader Base
  | ⟨.word "null",_⟩::rest => some (.null,rest)
  | ⟨.word "undefined",_⟩::rest => some (.undef,rest)
  | ts => do pure (.object,← take [.lc,.rc] ts)

def trial (t : Tokens) : Option (Trial × Tokens) := do
  let (x,t) ← word (← take [.word "assert",.dot,.word "throws",.lp] t)
  let expected ← match x with
    | "DummyError" => some Expected.dummy
    | "TypeError" => some Expected.typeError
    | _ => none
  let t ← take [.comma,.word "function",.lp,.rp,.lc] t
  let (base,t) ← if let some t := take [.word "var",.word "base",.eq] t then do
    let (base,t) ← baseValue t
    pure (some base,← take [.semi] t)
  else pure (none,t)
  let t ← take [.word "var",.word "prop",.eq] t
  let (property,t) ← if let some t := take [.lc,.word "toString",.colon] t then do
    let (e,t) ← closure t
    pure (KeyExpression.object e,← take [.rc] t)
  else do
    let (e,t) ← closure t
    pure (KeyExpression.call e,t)
  let (rhs,t) ← closure (← take [.semi,.word "var",.word "expr",.eq] t)
  let t ← if base.isSome then take [.semi,.word "base"] t else
    take [.semi,.word "class",.word "C",.word "extends",.word "class",.lc,.rc,.lc,
      .word "m",.lp,.rp,.lc,.word "super"] t
  let t ← take [.lb,.word "prop"] t
  let t ← match property with
    | .call _ => take [.lp,.rp,.rb] t
    | .object _ => take [.rb] t
  let t ← take [.eq,.word "expr",.lp,.rp,.semi] t
  let t ← if base.isSome then pure t else
    take [.rc,.rc,.lp,.word "new",.word "C",.lp,.rp,.rp,.dot,.word "m",.lp,.rp,.semi] t
  return (⟨expected,base,property,rhs⟩,← message (← take [.rc] t))

def startThrows := take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
  .word "function",.lp,.rp,.lc]

def count (t : Tokens) : Option Program := do
  let (initial,t) ← CompoundAccess.Read.initial t
  let (target,t) ← if let some t := take [.word "var",.word "base",.eq] t then do
    let (base,t) ← baseValue t
    let t ← startThrows (← take [.semi] t)
    pure (Target.member base,← take [.word "base",.dot,.word "prop"] t)
  else do
    let t ← take [.word "class",.word "C",.lc,.word "static",.word "m",.lp,.rp,.lc,
      .word "super"] t
    if let some t := take [.dot,.word "x"] t then pure (Target.staticMethod (str "x"),t)
    else do
      let (n,t) ← nat (← take [.lb] t)
      pure (Target.staticMethod (num n),← take [.rb] t)
  let (amount,t) ← nat (← take [.eq,.word "count",.word "+="] t)
  let t ← take [.semi] t
  let t ← match target with
    | .member _ => pure t
    | .staticMethod _ => do
      let t ← take [.rc,.rc,.word "Object",.dot,.word "setPrototypeOf",.lp,.word "C",
        .comma,.word "null",.rp,.semi] t
      take [.word "C",.dot,.word "m",.lp,.rp,.semi] (← startThrows t)
  let (expected,[]) ← CompoundAccess.Read.count (← message (← take [.rc] t)) | none
  return .count ⟨initial,target,amount,expected⟩

def checkedKey (t : Tokens) : Option Program := do
  let t ← take [.word "var",.word "propKeyEvaluated",.eq,.word "false",.semi,
    .word "var",.word "base",.eq,.lc,.rc,.semi,.word "var",.word "prop",.eq,
    .lc,.word "toString",.colon,.word "function",.lp,.rp,.lc,
    .word "assert",.lp,.bang,.word "propKeyEvaluated",.rp,.semi,
    .word "propKeyEvaluated",.eq,.word "true",.semi,.word "return"] t
  sameLine t
  let (.string name,t) ← stringKey t | none
  guard (name != GeneratorMeta.ascii "__proto__")
  let t ← take [.semi,.rc,.rc,.semi,.word "var",.word "expr",.eq,.word "function",
    .lp,.rp,.lc,.word "return"] t
  sameLine t
  let (v,t) ← literal t
  let [] ← take [.semi,.rc,.semi,.word "base",.lb,.word "prop",.rb,.eq,.word "expr",
    .lp,.rp,.semi] t | none
  return .checkedKey name v
end Read

def parse (t : Tokens) : Option Program := do
  if let some t := ProtoRealm.Read.take [.word "function",.word "DummyError",.lp,
      .rp,.lc,.rc] t then
    let (first,t) ← Read.trial t
    let (second,[]) ← Read.trial t | none
    return .errors first second
  Read.count t <|> Read.checkedKey t
end JsProof.Test262.AssignmentProperty
