import ObjectEnumerateOrdinary
import ObjectDefineProperty
import ObjectIntegrityOrdinary
import Test262ProxyCallTerms
import Test262ConstantNumbers

/-!
Closed synchronous enumeration Scripts. Inputs, property keys, getter
effects, descriptor literals and result projections are kept distinct.
Every query records whether it is discarded, bound, compared or caught.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.Enumerate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Tokens := Runtime.Tokens
def lexAll := ProtoRealm.lexAll
abbrev API := Objects.Enumerate.Method

def display : API → String
  | .names => "Object.getOwnPropertyNames"
  | .symbols => "Object.getOwnPropertySymbols"
  | .reflect => "Reflect.ownKeys"
  | .enumerable .keys => "Object.keys"
  | .enumerable .values => "Object.values"
  | .enumerable .entries => "Object.entries"

inductive Atom where
  | literal (value : V)
  | localName (name : String)
  | registry (label : Text)
  deriving Repr, Lean.ToExpr

inductive Label where
  | plain (k : Key)
  | indirect (name : String)
  | registry (label : Text)
  deriving Repr, Lean.ToExpr

inductive Effect where
  | none
  | write (other : Option String) (k : Key) (v : V)
  | hide (k : Key)
  | remove (k : Key)
  deriving Repr, Lean.ToExpr

structure Getter where
  effect : Effect
  result : V
  deriving Repr, Lean.ToExpr

inductive Member where
  | data (value : Atom)
  | getter (action : Getter)
  | function
  deriving Repr, Lean.ToExpr

structure Patch where
  value : Option Atom := none
  getter : Option Getter := none
  setter : Bool := false
  writable : Option Bool := none
  enumerable : Option Bool := none
  configurable : Option Bool := none
  deriving Repr, Lean.ToExpr

inductive Input where
  | simple (value : Atom)
  | symbol
  | record (entries : List (Label × Member))
  | array (slots : List (Option Atom))
  | create (prototype : String)
  | string (units : Text)
  deriving Repr, Lean.ToExpr

structure Path where
  root : String
  indices : List Nat
  deriving Repr, Lean.ToExpr

inductive View where
  | read (path : Path)
  | length (path : Path)
  | own (path : Path) (k : Key)
  | isArray (path : Path)
  | instance (path : Path)
  | extensible (path : Path)
  | integrity (path : Path) (frozen : Bool)
  deriving Repr, Lean.ToExpr

structure Query where
  method : API
  input : Input
  deriving Repr, Lean.ToExpr

inductive Goal where
  | discard
  | store (target : String) (fresh mapKeys : Bool)
  | length (v : Atom)
  | compare (expected : Input)
  | throws (counter : Option String)
  deriving Repr, Lean.ToExpr

inductive Command where
  | bind (name : String) (input : Input)
  | arrow (name : String)
  | counter (name : String)
  | tag (name : String) (array : String)
  | set (name : String) (property : Label) (value : Atom)
  | define (name : String) (property : Label) (patch : Patch)
  | erase (name : String) (property : Label)
  | request (query : Query) (result : Goal)
  | same (term : View) (value : Atom)
  | compare (left : String) (right : Input)
  deriving Repr, Lean.ToExpr

structure Program where
  commands : List Command
  deriving Repr, Lean.ToExpr

def Command.observes : Command → Bool
  | .request .. => true
  | _ => false
end JsProof.Test262.Enumerate
