import Test262ModuleDynamic
import Test262ModuleGlobalRun
import Test262ModuleGlobalRead

/-!
A single dynamic request fulfilled with an actual module namespace.
The caller can be its own target. Reuse the live module environment and
the global callback semantics. Each read after a mutation must consult
the current slot. A callable then property requires a different job model.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleThen
open Values

abbrev Tokens := Runtime.Tokens
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)
abbrev Goal := ModuleDynamic.Goal
abbrev Surround := ModuleDynamic.Surround
abbrev Target := ModuleGlobal.Unit
abbrev World := ModuleGlobal.World

inductive Access where
  | read
  | name
  | call (op : ModuleLive.Call)
  deriving DecidableEq, Repr

inductive Action where
  | observe (key : String) (operation : Access) (expected : Datum)
  | write (name : String) (value : Datum)
  | invoke (key : String)
  | count
  deriving DecidableEq, Repr

def Action.comparison : Action → Bool
  | .observe .. => true
  | _ => false

def Action.helper : Action → Bool
  | .invoke _ => true
  | _ => false

inductive Frame where
  | direct (scope : Surround)
  | asyncSide
  | awaitHandler
  | awaitNamespace
  | generatorCount (expected : Datum)
  | generatorValue
  | asyncBody
  deriving DecidableEq, Repr

def Frame.entersOnce : Frame → Bool
  | .direct scope => scope.entersOnce
  | _ => true

def Frame.iterator : Frame → Bool
  | .generatorValue => true
  | _ => false

def Frame.internal : Frame → Bool
  | .awaitHandler | .generatorCount _ | .asyncBody => true
  | _ => false

structure Chain where
  path : String
  identity : Bool
  deriving Repr, DecidableEq

structure Program where
  chain : Chain
  frame : Frame
  body : List Action
  deriving Repr, DecidableEq

structure Context where
  goal : Goal
  helper : Bool
  deriving Repr, DecidableEq

-- A closed program executes its only module once, including for an
-- asynchronous request back to the entry module.
structure Request where
  target : Target
  program : Program
  deriving Repr, DecidableEq

def Request.name (r : Request) := r.target.name

def Request.db (r : Request) : Modules.Table :=
  ModuleLive.database [r.target.project]

def Request.ns (r : Request) : ModuleLive.V :=
  .space r.name

def Request.noThen (r : Request) (w : World) : Bool :=
  decide (ModuleLive.member r.db w.locals "then" r.ns = some (.value ModuleLive.undef))

def Request.execute (r : Request) : Option World :=
  ModuleEffects.complete (ModuleGlobal.model ModuleGlobal.standard) [r.target] r.name

theorem Request.executed {r : Request} {w} (ok : r.execute = some w) :
    ModuleEffects.Evaluated (ModuleGlobal.model ModuleGlobal.standard) [r.target] r.name w :=
  ModuleEffects.complete_sound _ ok

end JsProof.Test262.ModuleThen
