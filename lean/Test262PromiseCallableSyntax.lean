import Test262ProxyCreateRead
import Test262ProxyCreateInspect
import Test262PromiseExecutorConstructor
import Test262PromiseMethodOnce

/-!
Seven Promise-created built-in function families. The reader fixes which callback position is captured. Every file ends in one complete observation group, with optional helper availability checked separately from the parsed syntax.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseCallable
open Values Objects

abbrev Helpers := GeneratorMeta.Helpers

inductive Group where
  | all
  | settled (reject : Bool)
  | any
  deriving Repr, Lean.ToExpr, DecidableEq

def Group.reject : Group → Bool
  | .all => false
  | .settled b => b
  | .any => true

inductive Origin where
  | executor
  | resolving (reject : Bool)
  | element (group : Group)
  deriving Repr, Lean.ToExpr, DecidableEq

def Origin.binding : Origin → String
  | .executor => "executorFunction"
  | .resolving true => "rejectFunction"
  | .resolving false => "resolveFunction"
  | .element g => if g.reject then "rejectElementFunction" else "resolveElementFunction"

def Origin.arity : Origin → Nat
  | .executor => 2
  | .resolving _ | .element _ => 1

inductive Test where
  | extensible
  | parent
  | ordered
  | nonConstructor (prototype : Bool) (helper : Option Bool)
  | descriptor (preliminary : Option Nat) (field : Key) (expected : Datum) (w e c : Bool)
  deriving Repr, Lean.ToExpr

def Test.requires : Test → Helpers
  | .nonConstructor _ (some _) => .ctor
  | .descriptor .. => .property
  | _ => .plain

structure File where
  origin : Origin
  test : Test
  deriving Repr, Lean.ToExpr

end JsProof.Test262.PromiseCallable
