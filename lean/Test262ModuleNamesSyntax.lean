import Test262ModuleNamesKey
import Test262ModuleEffects
import Test262GlobalNames

/-!
Public names use checked UTF-16 keys. Locals remain source identifiers.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleNames
open ModuleLive

open Values

inductive Access where
  | get | has | erase (strict : Bool) | put (strict : Bool) (value : Datum)
  deriving Repr

inductive Term where
  | literal (d : Datum)
  | localName (x : String)
  | global (key : String)
  | property (base : String) (via : Option String) (name : String) (op : Access)
  | typeOf (t : Term)
  deriving Repr

inductive Assertion where
  | same (equal : Bool) (a b : Term)
  | throws (e : Runtime.Error) (expr : Term)
  deriving Repr

inductive Action where
  | core (op : Cmd)
  | assignGlobal (key localName : String)
  | observe (a : Assertion)
  deriving Repr

def Action.project : Action → Cmd
  | .core cmd => cmd
  | _ => .empty

structure Program where
  name : String
  code : List Action
  deriving Repr

def Program.project (u : Program) : UnitSource := ⟨u.name,u.code.map Action.project⟩

def bindingOK (x : String) : Bool :=
  ModuleLive.Parse.allowed x && !["globalThis","Reflect","eval","arguments"].contains x

-- References through the global object are limited to fresh string keys
-- outside both the realm inventory and the assertion harness.
def supported : Cmd → Bool
  | .declaration x (.variable none)
  | .declaration x (.variable (some (.literal _)))
  | .declaration x (.lexical _ (.literal _))
  | .declaration x (.definition _ (.ordinary (.basic _)) true)
  | .assign x (.literal _) | .request _ (.namespaceObject x)
  | .request _ (.named _ x) => bindingOK x
  | .request _ .effect | .publish .. | .forward .. | .star .. | .empty => true
  | _ => false

def admissible (p : Program) : Bool :=
  p.project.code.all supported && Modules.admissible (record p.project.code)

structure World where
  locals : Env
  properties : List (String × V) := []
  checks : Nat := 0
  deriving Repr

end JsProof.Test262.ModuleNames
