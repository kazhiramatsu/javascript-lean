import Test262PromiseCallableAllocation
import Test262GeneratorMetaObserve

/-!
Synchronous Promise intrinsics, a single native instance, or a newly returned withResolvers record. Observations precede the destructive property helper calls. Probes request data fields or the built-in Symbol.species accessor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseSurface
open Objects (Key ObjectId)
open Values (Datum Text)
open GeneratorMeta (key)

abbrev Helpers := GeneratorMeta.Helpers
abbrev V := GeneratorMeta.V
abbrev World := GeneratorMeta.World
abbrev Tokens := Runtime.Tokens
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)
abbrev lexAll := ProxyCreate.lexAll

inductive Method where
  | recover | cleanup | chain
  deriving Repr, DecidableEq, Lean.ToExpr

def Method.name : Method → String
  | .recover => "catch"
  | .cleanup => "finally"
  | .chain => "then"

def Method.arity : Method → Nat
  | .chain => 2
  | _ => 1

inductive Setup where
  | bare
  | create (expected : Bool)
  | pending
  | ready (n : Nat)
  | bundle
  deriving Repr, Lean.ToExpr

inductive Expr where
  | literal (value : Datum)
  | ctor
  | proto
  | instance
  | fromDesc (setter : Bool)
  | method (fromInstance : Bool) (method : Method)
  | parent
  | objectPrototype
  | species
  | protoCtor
  | toStringTag
  | arity (e : Expr)
  | name (e : Expr)
  | kind (e : Expr)
  | function (e : Expr)
  | inherits (e : Expr)
  deriving Repr, Lean.ToExpr

inductive Check where
  | same (a b : Expr)
  | different (a b : Expr)
  | order
  deriving Repr, Lean.ToExpr

structure Spec where
  expected : Option Datum
  writable : Bool
  enumerable : Bool
  configurable : Bool
  deriving Repr, Lean.ToExpr

inductive Owner where
  | proto | getter | record
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Probe where
  | data (onObject : Owner) (field : Key) (spec : Spec)
  | accessor (verifyReadonly : Bool)
  deriving Repr, Lean.ToExpr

structure File where
  setup : Setup := .bare
  checks : List Check := []
  probes : List Probe := []
  deriving Repr, Lean.ToExpr

def File.required (f : File) : Helpers :=
  match f.setup with
  | .create _ => .ctor
  | _ => if f.probes.isEmpty then .plain else .property

def File.hasTest (f : File) : Bool :=
  match f.setup with
  | .create _ => true
  | _ => !f.checks.isEmpty || !f.probes.isEmpty

def speciesKey := Key.symbol 1

def fieldName : Bool → Key
  | false => key "resolve"
  | true => key "reject"

end JsProof.Test262.PromiseSurface
