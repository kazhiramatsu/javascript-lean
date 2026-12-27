import Test262ModuleMetaHeap

/-!
Declarations in an extensibility guard are hoisted even when the block is skipped.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleMeta
open ModuleLive

open Values

inductive Inspect where
  | extensible | sealedProp | frozen | prototype
  deriving Repr

inductive Term where
  | current | immediate
  | literal (d : Datum)
  | variable (x : String)
  | call (x : String)
  | kind
  | inspect (op : Inspect)
  | property (key : Text)
  | descriptor (key : Text)
  | remove (key : Text)
  deriving Repr

inductive Attempt where
  | call | construct | runEval (direct : Bool) (code : Text)
  deriving Repr

inductive Test where
  | equal (positive : Bool) (lhs rhs : Term)
  | throws (expected : Runtime.Error) (op : Attempt)
  deriving Repr

inductive Change where
  | put (key : Text) (value : Datum)
  | prevent | seal | freeze
  | setPrototype (x : Option String)
  deriving Repr

inductive Effect where
  | assign (x : String) (rhs : Option Term)
  | mutate (update : Change)
  | observe (test : Test)
  | evaluate (t : Term)
  deriving Repr

inductive Action where
  | link (items : Code)
  | function (name : String) (returns : Bool)
  | perform (e : Effect)
  | whenExtensible (body : List Effect)

structure Program where
  name : String
  code : List Action

def Effect.project : Effect → Code
  | .assign name _ => [.declaration name (.variable none)]
  | _ => []

-- The projection supplies only binding creation, resolution and dependency
-- order. A function's actual behavior is selected by its definition site.
def Action.project : Action → Code
  | .link items => items
  | .function name _ => [.declaration name (.definition name (.ordinary (.basic .undef)) true)]
  | .perform e => e.project
  | .whenExtensible block => block.flatMap Effect.project

def Program.project (p : Program) : UnitSource :=
  ⟨p.name,p.code.flatMap Action.project⟩

def reserved (x : String) : Bool :=
  ["Object","eval","assert","TypeError","SyntaxError","undefined","arguments"].contains x

def safe : Cmd → Bool
  | .declaration x _ | .request _ (.named _ x) => !reserved x
  | .request _ .effect | .publish .. | .forward .. | .star .. => true
  | _ => false

def admissible (u : Program) : Bool :=
  u.project.code.all safe && Modules.admissible (record u.project.code)

structure World where
  locals : Env
  objects : State := {}
  assigned : List (Location × Objects.Value) := []
  functions : List (Location × Bool) := []
  checks : Nat := 0

end JsProof.Test262.ModuleMeta
