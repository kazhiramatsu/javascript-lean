import Test262ModuleThenImport
import Test262ModuleNamespacePass

/-!
A dynamic import returns the namespace of a closed module graph. Only
the request target and its dependencies are linked as static modules.
The caller executes its own callback or await continuation, with the
strictness inherited from its Script or Module source.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleImportSpace
open Values

open ModuleNamespace

abbrev Goal := ModuleDynamic.Goal
abbrev Tokens := Runtime.Tokens
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

def strict : Goal → Bool
  | .script b => b
  | .module => true

inductive Frame where
  | handler
  | awaiting (fn : String)
  deriving Repr, DecidableEq

structure Program where
  pre : List Action
  helper : Bool
  frame : Frame
  param : String
  specifier : String
  body : List Action
  deriving Repr

structure Request where
  goal : Goal
  owner : String
  program : Program
  deps : List ModuleNamespace.Unit
  deriving Repr

def Request.db (r : Request) : Modules.Table :=
  ModuleLive.database (ModuleEffects.projected model r.deps)

def Request.load (r : Request) : Option World :=
  ModuleEffects.complete model r.deps r.program.specifier

def Request.space (r : Request) : ModuleLive.V := .space r.program.specifier

-- A namespace with a callable 'then' is a thenable. This fragment
-- excludes the key entirely, before fulfilling the import capability.
def Request.noThen (r : Request) : Bool :=
  has r.db r.program.specifier (.name "then") == some false

theorem loaded {r : Request} {w} (ok : r.load = some w) :
    ModuleEffects.Evaluated model r.deps r.program.specifier w :=
  ModuleEffects.complete_sound model ok

theorem loaded_unique {r : Request} {a b} (x : r.load = some a) (y : r.load = some b) : a = b :=
  ModuleEffects.Evaluated.unique model (loaded x) (loaded y)

end JsProof.Test262.ModuleImportSpace
