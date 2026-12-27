import Test262ModuleEffects
import Test262ModuleNamespaceKeys

/-!
Syntax and observation boundary for namespace operations.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleNamespace
open Values

open ModuleLive

inductive KeyExpr where
  | constant (key : Key)
  | variable (x : String)
  deriving Repr, DecidableEq

-- One optional namespace-valued re-export.
structure Path where
  root : String
  field : Option String := none
  deriving Repr, DecidableEq

inductive Access where
  | has | own | enumerable | descriptor | delete (strict : Bool)
  | set (strict : Bool) (d : Datum)
  | define (throwing : Bool) (change : Change)
  deriving Repr, DecidableEq

inductive Proto where
  | get | instance | extensible | prevent (reflect : Bool)
  | change (reflect : Bool) (other : Option String)
  deriving Repr, DecidableEq

inductive Term where
  | literal (value : Datum)
  | localName (x : String)
  | get (x : String) (key : KeyExpr)
  | typeOfMember (x : String) (key : KeyExpr)
  | typeOfSetPrototype
  | apply (op : Access) (base : Path) (key : KeyExpr)
  | proto (op : Proto) (base : Path)
  | list (op : Selection) (base : Path)
  | symbol | object
  | lengthTest (x : String) (inclusive : Bool) (n : Nat)
  | tagTest (x : String) (minimum : Nat)
  | enumerate (base : Path)
  | freeze (base : Path)
  | frozen (base : Path) (negated : Bool)
  deriving Repr, DecidableEq

inductive Assertion where
  | same (equal : Bool) (l r : Term)
  | throws (e : Runtime.Error) (t : Term)
  deriving Repr, DecidableEq

structure Setter where
  key : String
  destination : String
  useReceiver : Bool
  deriving Repr, DecidableEq

structure Base where
  location : Location
  receiver : String
  setter : Option Setter
  deriving Repr, DecidableEq

inductive Constructor where
  | base (parent : Base)
  | derived (parent : Base) (key : String) (rhs : Datum)
  deriving Repr, DecidableEq

inductive Sequence where
  | inlineKeys (items : List KeyExpr)
  | saved (name : String)
  | spread (name : String) (suffix : List KeyExpr)
  deriving Repr, DecidableEq

-- Loop variables can only occur in the property-key position and in
-- side-effect-free assertion messages. Values here have no user hooks.
inductive Expect where
  | completion (expected : Datum)
  | identity (name : String)
  | raised (error : Runtime.Error)
  deriving Repr, DecidableEq

inductive Iteration where
  | define (base : Path) (throwing : Bool) (change : Change) (expected : Expect)
  | writable (base : Path) (expected : Bool)
  deriving Repr, DecidableEq

inductive Action where
  | collection (x : String) (items : List String)
  | forKeys (sequence : Sequence) (body : List Iteration)
  | retry (sequence : String) (start extra : Nat) (base : Path) (expected : Runtime.Error)
  | base (name receiver : String) (setter : Option Setter)
  | derived (name parent key : String) (rhs : Datum)
  | construct (name : String) (expected : Option Runtime.Error)
  | core (cmd : Cmd)
  | save (declare : Bool) (x : String) (rhs : Term)
  | observe (check : Assertion)
  | perform (t : Term)
  deriving Repr, DecidableEq

def Action.project : Action → Cmd
  | .core cmd => cmd
  | .save true x _ => .declaration x (.variable none)
  | .collection x _ => .declaration x (.lexical true (.literal .undef))
  | .base x .. | .derived x .. => .declaration x (.definition x (.classDecl none none) false)
  | _ => .empty

structure Unit where
  name : String
  code : List Action
  deriving Repr, DecidableEq

def Unit.project (u : Unit) : UnitSource := ⟨u.name,u.code.map Action.project⟩

def unshadowed (x : String) : Bool :=
  !["Object","Reflect","Symbol","String","Test262Error","assert","undefined",
    "TypeError","ReferenceError","arguments","eval"].contains x

def reserved (aux : List String) (x : String) : Bool :=
  !unshadowed x || aux.contains x

-- Descriptor snapshots, fresh symbols and arrays live only in private
-- local var bindings. They cannot be exported, obtained from imports or
-- referenced from core expressions. Core declarations may still be
-- updated by the defining module with ordinary scalar literals.
def coreAllowed (aux : List String) : Cmd → Bool
  | .request _ (.namespaceObject x) | .request _ (.named _ x) |
    .declaration x (.definition ..) | .declaration x (.lexical _ (.literal _)) |
    .declaration x (.variable (some (.literal _))) | .assign x (.literal _) =>
      !reserved aux x
  | .declaration x (.variable none) => unshadowed x
  | .publish x _ => !(aux.contains x)
  | .request _ .effect | .forward .. | .star _ | .empty => true
  | _ => false

def privateNames (code : List Action) : List String :=
  code.filterMap fun a => match a with
    | .save _ x _ | .collection x _ => some x
    | _ => none

def classAllowed (aux : List String) : Action → Bool
  | .base name receiver setter =>
    !reserved aux receiver && name != receiver &&
    (match setter with
     | none => true
     | some method => method.key != "constructor" &&
         method.destination != name && !reserved aux method.destination)
  | .derived name parent key _ =>
    name != parent && !reserved aux parent && key != "__proto__"
  | .construct name _ => !reserved aux name
  | _ => true

def safe (aux : List String) : Action → Bool
  | .collection name _ => unshadowed name
  | a => coreAllowed aux a.project && classAllowed aux a

def allowed (u : Unit) : Bool :=
  let aux := privateNames u.code
  u.code.all (safe aux) && Modules.admissible (record u.project.code)

-- Stored descriptor values are immutable observations. Object identity
-- outside the core is not observed in this fragment.
inductive Item where
  | plain (v : V)
  | descriptor (d : Descriptor)
  | symbol | object
  | keys (xs : List Key)
  deriving Repr, DecidableEq

abbrev Observed := Option (Outcome Item)
abbrev Saved := List (Location × Item)

structure World where
  locals : Env
  saved : Saved := []
  constructors : List (Location × Constructor) := []
  checks : Nat := 0
  deriving Repr

end JsProof.Test262.ModuleNamespace
