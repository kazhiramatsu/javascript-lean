import Test262CompoundEnvRealm

/-!
Resolve an absent left input, or read an absent right input after
resolving a fresh var on the left. Keep the eval source and the form
of exception observation distinct.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.CompoundMissing
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open Objects.Compound (Operator)
open CompoundEnv (context initial unsupported referenceError referenceMatch)
open Objects.Compound.Env (Record)
abbrev Tokens := Compound.Tokens

inductive Fault where
  | lhs (unbound : String) (op : Operator) (rhs : V)
  | rhs (binding : String) (old : V) (op : Operator) (unbound : String)
  deriving Repr, Lean.ToExpr

def Fault.valid : Fault → Bool
  | .lhs absent .. => Realm.scriptIdentifier absent
  | .rhs binding _ _ absent =>
    Realm.scriptIdentifier binding && Realm.scriptIdentifier absent && decide (binding ≠ absent)

inductive Assertion where
  | instanceOf
  | constructor (readBack : Option V)
  deriving Repr, Lean.ToExpr

structure Test where
  fault : Fault
  assertion : Assertion
  deriving Repr, Lean.ToExpr

inductive Program where
  | direct (test : Test)
  | eval (source : Text)
  deriving Repr, Lean.ToExpr
end JsProof.Test262.CompoundMissing
