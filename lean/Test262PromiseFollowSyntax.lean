import Test262PromiseBirthConstruct
import Test262PromiseCallableCapture

/-!
A custom constructor can return an explicit, pending native promise or its own newly allocated this object. Its executor receives a pair of user callbacks. Selection belongs to the static method after construction.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseFollow
abbrev V := Objects.Value
abbrev World := GeneratorMeta.World
abbrev Memory := PromiseMethod.World
abbrev Tokens := Runtime.Tokens
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)
abbrev lexAll := PromiseMethod.lexAll

inductive Method where
  | resolve | reject
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Input where
  | absent
  | literal (x : Values.Datum)
  | object
  deriving Repr, Lean.ToExpr

inductive Body where
  | skip | fail | increment | record (increment strictDirective : Bool)
  deriving Repr, Lean.ToExpr, DecidableEq

structure Callbacks where
  resolve : Body
  reject : Body
  deriving Repr, Lean.ToExpr

def Callbacks.select (fs : Callbacks) : Method → Body
  | .resolve => fs.resolve
  | .reject => fs.reject

inductive Factory where
  | wrapper (callbacks : Callbacks)
  | direct (strictDirective : Bool) (expectZero : Nat)
  deriving Repr, Lean.ToExpr

def Factory.callbacks : Factory → Callbacks
  | .wrapper fs => fs
  | .direct directive _ => ⟨.record true directive,.fail⟩

def Factory.beforeCheck : Factory → Option Nat
  | .wrapper _ => none
  | .direct _ n => some n

inductive Term where
  | count | receiver | argsType | argsLength | arg
  | expectedThis | object | literal (x : Values.Datum)
  deriving Repr, Lean.ToExpr

structure Check where
  left : Term
  right : Term
  deriving Repr, Lean.ToExpr

structure Program where
  method : Method
  factory : Factory
  input : Input
  catches : Bool
  checks : List Check := []
  deriving Repr, Lean.ToExpr

end JsProof.Test262.PromiseFollow
