import Test262ModuleThenMembership
import Test262ModuleEffects

/-!
Bindings in cyclic module graphs. A forwarding export contributes
a resolution entry without introducing a local binding. The caller can
inspect its own still-uninitialized declaration through the resulting
import. The same spelling can be unresolvable in the forwarding module.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleBindings
open Values

open ModuleLive

abbrev Tokens := Runtime.Tokens
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

inductive Index where
  | length | item (n : Nat)
  deriving DecidableEq, Repr

structure Flavor where
  asynchronous : Bool
  generator : Bool
  deriving DecidableEq, Repr

-- Never invoke a default declaration in the property-write fragment.
-- Only its declaration site and object identity are observable there.
def Flavor.body (k : Flavor) : Callable :=
  if k.generator then .generator .undef else .ordinary (.basic .undef)

inductive Action where
  | core (cmd : Cmd)
  | log (name : String)
  | capture (useName catchName output : String)
  | read (name : String) (index : Index) (expected : Datum)
  | inspect (x : String)
  | again (name : String)
  | ownKey (literal : ModuleThen.Literal)
  | callable (name : String) (kind : Flavor)
  | field (name key : String) (value : Datum)
  deriving DecidableEq, Repr

-- Reserve the lexical array cell during linking. A second store
-- records its contents once its initializer runs. All later reads
-- distinguish it from a scalar with an undefined value.
def Action.project : Action → Cmd
  | .core cmd => cmd
  | .log x => .declaration x (.lexical true (.literal .undef))
  | .ownKey x => .declaration "*default*" (.lexical true (.literal (.flag x.own)))
  | .callable x k => .declaration x (.definition x k.body true)
  | _ => .empty

structure Program where
  name : String
  code : List Action
  deriving Repr

def Program.project (p : Program) : UnitSource := ⟨p.name,p.code.map Action.project⟩

inductive Event where
  | caught (key : Location) (x : String) (error typeName : String)
  | observed (key : Location) (index : Index) (value : Datum)
  | declare (key : Location) (kind : Flavor)
  | write (key : Location) (field : String) (value : Datum)
  | repeated (key : Location)
  | membership (literal : ModuleThen.Literal)
  | reference (x : String)
  deriving Repr

structure World where
  env : Env
  arrays : List (Location × List Datum) := []
  events : List Event := []
  checks : Nat := 0
  properties : List (Location × String × Datum) := []
  deriving Repr

end JsProof.Test262.ModuleBindings
