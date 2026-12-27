import Test262PromiseLiftSpecies
import ObjectRules

/-!
The admitted synchronous Script can issue one native resolve-thenable job. A stored Job is separate from the reaction queue of the shared ledger. Unhandled-rejection diagnostics and successful scripts use disjoint gates.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseIdentity
open PromiseLift (Val Heap)
open Objects (ObjectId)

abbrev Tokens := Runtime.Tokens
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)
abbrev lexAll := PromiseMethod.lexAll

inductive Primitive where
  | literal (v : Values.Datum)
  | symbol
  deriving Repr, Lean.ToExpr

def Primitive.value : Primitive → Val
  | .literal v => .primitive v
  | .symbol => .symbol 1

structure Trial where
  assign : Primitive
  context : Primitive
  deriving Repr, Lean.ToExpr

inductive Channel where
  | resolve (hasValue : Bool)
  | reject
  deriving Repr, Lean.ToExpr

inductive Claim where
  | value (expected : Bool)
  | rejects (expected : Nat)
  deriving Repr, Lean.ToExpr

inductive Owner where
  | native
  | replacement (d : Values.Datum)
  deriving Repr, Lean.ToExpr

def Owner.value : Owner → Val
  | .native => .object PromiseLift.native
  | .replacement d => .primitive d

inductive File where
  | contexts (code : List Trial)
  | custom (body : List Channel) (tests : List Claim)
  | identity (owner : Owner) (same : Bool)
  deriving Repr, Lean.ToExpr

structure Job where
  source : ObjectId
  destination : Nat
  method : ObjectId
  deriving Repr

structure Started where
  heap : Heap
  answer : Objects.Completion Val
  next : Option Job := none
  deriving Repr

end JsProof.Test262.PromiseIdentity
